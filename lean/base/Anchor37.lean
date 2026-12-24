import Mathlib
/- Conditional on fixed differences, the coefficient-1 label of each
   disjoint slice completes its target uniquely. Shared identities may
   occur many times across windows. Ordered indices count uses, not keys. -/
namespace Anchor37
variable {K I J ID : Type} [Field K] [Fintype J]

def combine (w : J → K) (lo : K) (hi : J → K) : K :=
  lo + ∑ j, w j * hi j

theorem aggregateLine (w : J → K) (k v b : K) (u t : J → K) :
    combine w (v + k*b) (fun j => t j + k*u j) =
      combine w v t + k * combine w b u := by
  simp only [combine, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h : (∑ j, w j * (k * u j)) = ∑ j, k * (w j * u j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h]
  ring

abbrev Slices (I J K : Type) := (I → K) × (I → J → K)

/-- The index i identifies a unique slice. key i may coincide with
    key i' even when i and i' lie in different windows. -/
def compiled (w : J → K) (key : I → ID) (d : ID → K) (b : I → K) :
    Equiv.Perm (Slices I J K) where
  toFun x := (fun i => combine w (x.1 i) (x.2 i) + d (key i) * b i, x.2)
  invFun y := (fun i => y.1 i - d (key i) * b i - ∑ j, w j * y.2 i j, y.2)
  left_inv := by rintro ⟨x,u⟩; simp [combine]
  right_inv := by rintro ⟨y,u⟩; simp [combine]

/-- The entire observation can include the stopped transcript of a
    continuation, with any partial use of the issued anchors. -/
theorem replay [Fintype (Slices I J K)] (w : J → K)
    (key : I → ID) (d : ID → K) (b : I → K)
    (score : Slices I J K → Slices I J K → ℚ) :
    (∑ x, score x (compiled w key d b x)) =
    ∑ y, score ((compiled w key d b).symm y) y := by
  let e := compiled w key d b
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun y => score (e.symm y) y))

/-- A projection sampled before the corruption-side coin is fixed can be
    summed in either order as long as the keepGoing depends only on the
    independent random tape. No division by the probability of continuation. -/
theorem delayed [Fintype K] {T : Type} [Fintype T] (keepGoing : T → Bool)
    (shift : T → K) (stop : T → ℚ) (score : T → K → K → ℚ) :
    (∑ t, ∑ f, if keepGoing t then score t f (shift t + f) else stop t) =
    ∑ target, ∑ t, if keepGoing t then score t (target - shift t) target else stop t := by
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun x t =>
    if keepGoing t then score t (x - shift t) x else stop t)]
  apply Finset.sum_congr rfl
  intro t _
  let e : Equiv.Perm K := Equiv.addLeft (shift t)
  have h := Equiv.sum_comp e (fun x => if keepGoing t then score t (x - shift t) x else stop t)
  simpa [e] using h
end Anchor37
#print axioms Anchor37.aggregateLine
#print axioms Anchor37.compiled
#print axioms Anchor37.replay
#print axioms Anchor37.delayed
