# The Pythagorean theorem in Lean 4, explained for humans

This repo has a complete, machine-checked proof of the Pythagorean theorem written in
[Lean 4](https://lean-lang.org), plus a plain-English walkthrough you can follow with
high-school geometry and no Lean background.

- Proof: [`Pythagoras/Basic.lean`](Pythagoras/Basic.lean) (about 50 lines of proof)
- Lean version: **4.36.0** (pinned in `lean-toolchain`)
- Mathlib: **not used**. The proof needs only core Lean, so it builds in seconds with no big download.
- No `sorry`, no new axioms. The file ends with `#print axioms Pythagoras.pythagoras`, which reports only
  `propext` and `Quot.sound`, two standard axioms built into Lean's logic.

## Check it yourself

```sh
# 1. install elan, the Lean version manager: https://github.com/leanprover/elan
# 2. then, in this folder:
lake build
```

Expected output ends with:

```
info: Pythagoras/Basic.lean:82:0: 'Pythagoras.pythagoras' depends on axioms: [propext, Quot.sound]
Build completed successfully (6 jobs).
```

## 1. What exactly is proved

The classic statement: in a right triangle, the square on the long side equals the sum of the
squares on the two short sides.

To say this to a computer we use coordinates, the way you would on graph paper:

| Geometry idea | How the Lean file says it |
|---|---|
| A point in the plane | `Vec`, a pair of numbers `x` and `y` |
| The arrow from C to A | `A - C`, which is `(A.x - C.x, A.y - C.y)` |
| Squared length of an arrow `(x, y)` | `normSq`, which is `x*x + y*y` (this is the distance formula, squared) |
| Two arrows meet at a right angle | `Perp u v`, meaning the dot product `u.x*v.x + u.y*v.y` is 0 |

The main theorem, word for word:

```lean
theorem pythagoras (A B C : Vec) (right_angle_at_C : Perp (A - C) (B - C)) :
    normSq (A - B) = normSq (A - C) + normSq (B - C)
```

Read it as: "Take any three points A, B, C. If the sides CA and CB meet at a right angle at C,
then |AB|^2 = |CA|^2 + |CB|^2."

A note on scope: coordinates here are integers, because core Lean (without Mathlib) has integers
built in but not real numbers. The algebra in every step is exactly the same for real numbers;
only the number type would change. Two small checks at the bottom of the file confirm the
3-4-5 triangle works: C = (0,0), A = (3,0), B = (0,4) is a right angle at C, and |AB|^2 = 25.

Why is "dot product equals 0" the right meaning of "right angle"? For arrows u and v, the dot
product equals |u| times |v| times the cosine of the angle between them, and cos 90° = 0. It is the
standard way to say "perpendicular" with coordinates. (Example: (3,0) and (0,4) give 3*0 + 0*4 = 0.)

## 2. The proof, step by step

The whole idea fits in one line of algebra. Call the two legs u = A - C and v = B - C. Then the
hypotenuse is A - B = u - v, and

|u - v|^2 = |u|^2 - 2(u · v) + |v|^2 = |u|^2 + |v|^2, because u · v = 0.

The Lean file proves this in four small lemmas, each building on the last.

### Step 1: `sq_sub`, squaring a difference of two numbers

```lean
theorem sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b
```

This is the school identity (a - b)^2 = a^2 - 2ab + b^2. The Lean proof does what you would do on paper:

1. `rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]` multiplies out the brackets, giving
   a*a - a*b - (b*a - b*b).
2. `rw [Int.mul_comm b a]` turns b*a into a*b (order does not matter in multiplication).
3. `omega` finishes the bookkeeping: -ab - ab is -2ab, and minus a minus is a plus. `omega` is a
   built-in procedure that solves linear arithmetic, so here it treats `a*a`, `a*b` and `b*b` as
   three unknowns and just collects like terms.

### Step 2: `normSq_sub`, the same identity for arrows

```lean
theorem normSq_sub (u v : Vec) :
    normSq (u - v) = normSq u - 2 * dot u v + normSq v
```

An arrow has two coordinates, so we apply Step 1 twice:

1. `unfold normSq dot` and `simp only [sub_x, sub_y]` write everything out in coordinates:
   (ux - vx)^2 + (uy - vy)^2 on the left.
2. `rw [sq_sub u.x v.x, sq_sub u.y v.y]` uses Step 1 on the x part and on the y part.
3. `rw [Int.mul_add]` spreads the 2 across the dot product: 2(ux vx + uy vy) = 2 ux vx + 2 uy vy.
4. `omega` regroups the six terms so the two sides match.

This is sometimes called the law of cosines in vector form.

### Step 3: `pythagoras_vec`, the theorem for two perpendicular arrows

```lean
theorem pythagoras_vec (u v : Vec) (h : Perp u v) :
    normSq (u - v) = normSq u + normSq v
```

1. `rw [normSq_sub]` replaces the left side using Step 2: |u|^2 - 2(u · v) + |v|^2.
2. `unfold Perp at h` reveals what the hypothesis says: `dot u v = 0`.
3. `rw [h]` puts 0 in place of the dot product: |u|^2 - 2*0 + |v|^2.
4. `omega` simplifies 2*0 to 0. Done.

This is the heart of the theorem. The rest just connects arrows to the triangle.

### Step 4: `sub_sub_sub_cancel` and `pythagoras`, back to the triangle

`sub_sub_sub_cancel` says (A - C) - (B - C) = A - B. In words: the arrow from B to A is the
arrow from C to A minus the arrow from C to B. Lean checks each coordinate with `omega`
(the C's cancel).

Then the main theorem:

1. `rw [← sub_sub_sub_cancel A B C]` rewrites the hypotenuse AB as CA - CB.
2. `exact pythagoras_vec (A - C) (B - C) right_angle_at_C` applies Step 3 with u = CA and v = CB,
   using the right angle at C as the perpendicularity fact. `exact` means "this term is exactly the
   proof we need", and Lean checks that the types line up.

## 3. How Lean works, for beginners

**A proof assistant** is a program that checks mathematical proofs down to the last detail. You write
the statement and the proof in a precise language; Lean either accepts it or points to the exact step
that does not follow. It does not take your word for anything, not even "this is obvious".

**Types and propositions.** Everything in Lean has a type. `3 : Int` says 3 is an integer.
`Vec` is a type we defined: a pair of integers. The surprising idea is that statements are types too.
`normSq (A - B) = normSq (A - C) + normSq (B - C)` is a type, and a *proof* of that statement is a value
of that type. Proving a theorem means building a value of the right type. This is called the
"propositions as types" idea (or the Curry-Howard correspondence). A hypothesis like
`right_angle_at_C : Perp (A - C) (B - C)` is simply an input: "give me a proof of the right angle, and
I will give you a proof of the conclusion".

**Tactics.** Writing proof values by hand is tedious, so after `by` we give *tactics*: commands that
build the proof for us one move at a time. Lean keeps a "goal" (what is left to prove) and each tactic
changes it. The ones used here:

- `rw [fact]` rewrites the goal using an equation, like substituting in algebra.
- `unfold name` replaces a defined word with its definition.
- `simp only [...]` simplifies using a chosen list of facts.
- `omega` solves goals in linear integer arithmetic automatically.
- `exact proof` closes the goal with a finished proof.
- `decide` settles a concrete, checkable claim (like 3-4-5) by computing it.

**The kernel.** Tactics can be clever, and clever code can have bugs. So Lean does not trust them.
Every tactic produces a full proof term, and a small, separate program called the *kernel* re-checks
that term against a few basic rules of logic. Only if the kernel accepts it does the theorem count.
Because the kernel is small, it can be studied carefully, and you only need to trust it (plus the
statement you wrote) rather than every tactic. `#print axioms` shows which basic assumptions a proof
rests on. A cheat like `sorry` would show up there as `sorryAx`.

**Mathlib** is Lean's community math library: hundreds of thousands of definitions and theorems,
from algebra and analysis to geometry and topology, written and reviewed by volunteers. With Mathlib
you get real numbers, Euclidean spaces, angles and a `ring` tactic that would prove Step 1 in one word.
This repo deliberately avoids it so that every algebra step is visible and the build takes seconds.

## 4. Where Lean is used beyond this

- **Research mathematics.** Mathematicians formalize new results to be certain they are right. Well-known
  examples are the Liquid Tensor Experiment (checking a hard theorem of Peter Scholze) and the
  formalization of the Polynomial Freiman-Ruzsa conjecture proof, finished within weeks of the paper.
  There is also an ongoing project to formalize Fermat's Last Theorem.
- **Software verification.** Lean is also a programming language, so you can write a program and
  prove facts about it in the same file. Companies and researchers use it to verify parts of
  compilers, interpreters, and cloud systems (for example, AWS has used Lean for its Cedar policy language).
- **Hardware and cryptography.** Formal methods tools, including Lean, are used to check that
  circuits, cryptographic algorithms and smart contracts do what their specifications say, where a
  single bug can be very expensive.
- **AI theorem proving.** Because Lean gives a clear yes or no, it is a popular target for AI systems
  that search for proofs. Benchmarks like miniF2F and systems that solve olympiad problems in Lean
  rely on the kernel to rule out wrong answers.
- **Teaching.** Courses and games such as the Natural Number Game teach proof writing with
  instant feedback: students see exactly which step fails and why.

## Files

```
lean-toolchain        pins Lean 4.36.0
lakefile.toml         Lake build configuration
Pythagoras.lean       library root
Pythagoras/Basic.lean definitions, the four lemmas, the main theorem, 3-4-5 checks
```
