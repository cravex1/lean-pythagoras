/-
  The Pythagorean theorem, stated with coordinates.

  A point (or an arrow between two points) in the plane is a pair of integers.
  Two arrows meet at a right angle exactly when their dot product is 0.
  The squared length of an arrow (x, y) is x*x + y*y.

  Theorem: if the two legs CA and CB of triangle ABC are at a right angle at C,
  then |AB|^2 = |CA|^2 + |CB|^2.

  Only core Lean 4 is used (no Mathlib), so the algebra is done step by step
  with basic facts about integer addition and multiplication.
-/

namespace Pythagoras

/-- A point, or an arrow between two points, in the plane. -/
structure Vec where
  x : Int
  y : Int

/-- The arrow from point `q` to point `p`, written `p - q`. -/
def sub (p q : Vec) : Vec := ⟨p.x - q.x, p.y - q.y⟩

instance : Sub Vec := ⟨sub⟩

@[simp] theorem sub_x (p q : Vec) : (p - q).x = p.x - q.x := rfl
@[simp] theorem sub_y (p q : Vec) : (p - q).y = p.y - q.y := rfl

/-- Dot product. It is 0 exactly when two arrows are perpendicular. -/
def dot (u v : Vec) : Int := u.x * v.x + u.y * v.y

/-- Squared length of an arrow. -/
def normSq (u : Vec) : Int := dot u u

/-- Two arrows are at a right angle when their dot product is zero. -/
def Perp (u v : Vec) : Prop := dot u v = 0

/-- Step 1, one coordinate at a time: (a - b)^2 = a^2 - 2ab + b^2. -/
theorem sq_sub (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]   -- expand both brackets
  rw [Int.mul_comm b a]                         -- b*a is the same as a*b
  omega                                         -- collect: -ab - ab = -2ab

/-- Step 2, the whole arrow: |u - v|^2 = |u|^2 - 2 (u . v) + |v|^2. -/
theorem normSq_sub (u v : Vec) :
    normSq (u - v) = normSq u - 2 * dot u v + normSq v := by
  unfold normSq dot
  simp only [sub_x, sub_y]
  rw [sq_sub u.x v.x, sq_sub u.y v.y]           -- use step 1 on x and on y
  rw [Int.mul_add]                              -- 2(ux vx + uy vy) = 2 ux vx + 2 uy vy
  omega                                         -- regroup the six terms

/-- Step 3: the vector form. If u and v are perpendicular, |u - v|^2 = |u|^2 + |v|^2. -/
theorem pythagoras_vec (u v : Vec) (h : Perp u v) :
    normSq (u - v) = normSq u + normSq v := by
  rw [normSq_sub]                               -- step 2
  unfold Perp at h
  rw [h]                                        -- the dot product is 0
  omega                                         -- |u|^2 - 2*0 + |v|^2 = |u|^2 + |v|^2

/-- (A - C) - (B - C) = A - B: going C to A, minus going C to B, is going B to A. -/
theorem sub_sub_sub_cancel (A B C : Vec) : (A - C) - (B - C) = A - B := by
  show (⟨(A.x - C.x) - (B.x - C.x), (A.y - C.y) - (B.y - C.y)⟩ : Vec) = ⟨A.x - B.x, A.y - B.y⟩
  congr 1 <;> omega

/-- The Pythagorean theorem for triangle ABC with the right angle at C:
    |AB|^2 = |CA|^2 + |CB|^2. -/
theorem pythagoras (A B C : Vec) (right_angle_at_C : Perp (A - C) (B - C)) :
    normSq (A - B) = normSq (A - C) + normSq (B - C) := by
  rw [← sub_sub_sub_cancel A B C]               -- write AB as CA - CB
  exact pythagoras_vec (A - C) (B - C) right_angle_at_C

/-- A sanity check with the 3-4-5 triangle: C = (0,0), A = (3,0), B = (0,4). -/
example : normSq (⟨3, 0⟩ - ⟨0, 4⟩ : Vec) = 25 := by decide

example : Perp (⟨3, 0⟩ - ⟨0, 0⟩) (⟨0, 4⟩ - ⟨0, 0⟩) := by unfold Perp; decide

end Pythagoras

-- Show which axioms the main theorem depends on (expected: propext and Quot.sound only).
#print axioms Pythagoras.pythagoras
