import Mathlib

/- Algebraic part of the ordinary-OT to registered-OT bridge, independent of
   computational assumptions. Apply over ZMod 2 for serialized bit coordinates.
   No axiomatized OT, simulator, random oracle or unverified call here. -/
noncomputable section
namespace Registration37
variable {F I J K : Type} [Field F]

/-- On any restricted row with only the choice z possible, replace its
    intercept by the unique one extending this row with slope u. -/
theorem forcedRow (z w u u' : F) :
    w + z*u' = (w + z*(u' - u)) + z*u := by ring

/-- Row consistency implies the relation after arbitrary linear compression. -/
theorem project [Fintype I] (d x w q : I → F) (u : F)
    (aligned : ∀ i, q i = w i + x i * u) :
    (∑ i, d i * q i) = (∑ i, d i * w i) + (∑ i, d i * x i) * u := by
  simp_rw [aligned, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- Once a free-coordinate linear map is onto, every value has the same
    number of preimages. This also holds after adding forced contributions. -/
theorem equalFibres [AddCommGroup I] [AddCommGroup J]
    (D : I →+ J) (onto : Function.Surjective D) (offset y z : J) :
    Nonempty ({x : I // D x + offset = y} ≃ {x : I // D x + offset = z}) := by
  obtain ⟨a,ha⟩ := onto (z-y)
  refine ⟨⟨fun x => ⟨x.1+a, ?_⟩, fun x => ⟨x.1-a, ?_⟩, ?_, ?_⟩⟩
  · rw [map_add, ha, add_right_comm, x.property]
    abel
  · rw [map_sub, ha, sub_eq_add_neg, add_right_comm, x.property]
    abel
  · intro x; apply Subtype.ext; change x.val + a - a = x.val; abel
  · intro x; apply Subtype.ext; change x.val - a + a = x.val; abel

/-- Full identity target as an affine map. For arbitrary characteristic
    write W'=W+b-f*(U+a), subtraction is XOR in the protocol. -/
theorem translate (v w d u f a b : F) (h : v = w + d*u) :
    v+b+d*a = (w+b-f*(u+a)) + (d+f)*(u+a) := by rw [h]; ring

/-- One f for a whole session key, independent a,b per coordinate.
    The domain J may index 128-bit names or the rows of the matrix D. -/
abbrev Tape (B A E : Type) := (B → E) × (A → E) × (B → A → E)
def sender (d : J → F) (v : J → K → F) :
    Equiv.Perm (Tape J K F) where
  toFun r := (fun j => d j + r.1 j, r.2.1,
    fun j k => v j k + r.2.2 j k + d j * r.2.1 k)
  invFun z := (fun j => z.1 j - d j, z.2.1,
    fun j k => z.2.2 j k - d j * z.2.1 k - v j k)
  left_inv := by rintro ⟨f,a,b⟩; simp
  right_inv := by rintro ⟨f,a,b⟩; simp

def receiver (u : K → F) (w : J → K → F) :
    Equiv.Perm (Tape J K F) where
  toFun r := (r.1, fun k => u k + r.2.1 k,
    fun j k => w j k + r.2.2 j k - r.1 j * (u k + r.2.1 k))
  invFun z := (z.1, fun k => z.2.1 k - u k,
    fun j k => z.2.2 j k + z.1 j * z.2.1 k - w j k)
  left_inv := by rintro ⟨f,a,b⟩; simp
  right_inv := by rintro ⟨f,a,b⟩; simp

omit [Field F] in
/-- Replacing public shifts by inverse sampling with a specified ideal
    projection preserves any continuation score, also on abort prefixes. -/
theorem simulate [Fintype (Tape J K F)] (e : Equiv.Perm (Tape J K F))
    (obs : Tape J K F → Tape J K F → ℚ) :
    (∑ r, obs r (e r)) = ∑ target, obs (e.symm target) target := by
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.sum_comp e (fun y => obs (e.symm y) y))

end Registration37
#print axioms Registration37.forcedRow
#print axioms Registration37.project
#print axioms Registration37.equalFibres
#print axioms Registration37.translate
#print axioms Registration37.sender
#print axioms Registration37.receiver
#print axioms Registration37.simulate
