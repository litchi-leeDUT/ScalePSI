import AuditStep43
noncomputable section
namespace PSI.Reg43
open Collide37 Issue41
open scoped Classical
variable {A : Type} [AddCommGroup A]

/-- In characteristic two the same correction p0+p1+u works in either branch.
Here p is the available pad and b is the fresh pad of the other branch. -/
def cipher (x : Bool) (p u : A) : Equiv.Perm A where
  toFun b := if x then p-b-u else b-p-u
  invFun c := if x then p-(c+u) else c+u+p
  left_inv := by intro b; cases x <;> simp
  right_inv := by intro c; cases x <;> simp

theorem correction (x : Bool) (p b u : A) :
    (if x then p-cipher x p u b else p) = (if x then b else p) + (if x then u else 0) := by
  cases x <;> simp [cipher]
  abel

/-- The chosen pad may already have been queried. The one-time pad
consumed here is the *other* branch. -/
theorem eraseOther [Fintype A] (x : Bool) (p u : A) (f : A → A → ℝ) :
    avg (fun b => f (cipher x p u b) (if x then b else p)) =
      avg (fun c => f c (if x then p-c-u else p)) := by
  rw [← avg_equiv (cipher x p u) (fun c => f c (if x then p-c-u else p))]
  apply avg_ext
  intro b
  cases x
  · rfl
  · have h := correction true p b u
    simp only [↓reduceIte] at h
    simp only [↓reduceIte,h,add_sub_cancel_right]

variable {m : ℕ}
theorem senderAudit (z : Seed m 80) (score : Tag → (Fin m → Bit) → ℝ) :
    avg (fun v => avg (fun t : Tag => score (syndrome z (v,t)) v)) =
      avg (fun g => avg (score g)) := by
  rw [avg_swap (fun g v => score g v)]
  apply avg_ext
  intro v
  exact avg_equiv (Equiv.addLeft (Toe37.imageMap 80 v z)) (fun t => score t v)

/-- A single permutation of all addresses. No alignment of a 208-bit
top row with a lower block boundary is assumed. -/
def splitTape {B I J T : Type} (addr : I × J ≃ B) :
    (B → T) ≃ (I → J → T) where
  toFun x i j := x (addr (i,j))
  invFun y b := y (addr.symm b).1 (addr.symm b).2
  left_inv := by intro f; funext b; simp
  right_inv := by intro f; funext i j; simp

theorem splitLaw {B I J T : Type} [Fintype B] [Fintype I] [Fintype J] [Fintype T]
    (addr : I × J ≃ B) (s : (I → J → T) → ℝ) :
    avg (fun x : B → T => s (fun i j => x (addr (i,j)))) = avg s :=
  avg_equiv (splitTape addr) s

end PSI.Reg43
