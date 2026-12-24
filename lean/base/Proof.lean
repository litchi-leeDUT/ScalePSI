import Mathlib

/-! Fresh private proof masks. The degree convention is D = d-2. -/
noncomputable section
namespace PSI
open Polynomial
variable {K : Type} [Field K]

def Pad (K : Type) [Field K] (D : ℕ) := {r : K[X] // r.natDegree ≤ D}
def Fiber (D : ℕ) (c y : K) :=
  {r : K[X] // r.natDegree ≤ D+1 ∧ r.eval c = y}

def respond {D : ℕ} (c : K) (p : K[X]) (hp : p.natDegree ≤ D+1)
    (r : Pad K D) : Fiber D c (p.eval c) :=
  ⟨p + (X-C c) * r.val, by
    constructor
    · apply (natDegree_add_le ..).trans
      apply max_le hp
      refine (natDegree_mul_le).trans ?_
      rw [natDegree_X_sub_C]
      exact (add_le_add le_rfl r.property).trans (le_of_eq (Nat.add_comm _ _))
    · simp⟩

theorem response_bijection {D : ℕ} (c : K) (p : K[X]) (hp : p.natDegree ≤ D+1) :
    Function.Bijective (respond c p hp) := by
  constructor
  · intro a b h
    have he : p + (X-C c) * a.val = p + (X-C c) * b.val := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel₀ (X_sub_C_ne_zero c) (add_left_cancel he))
  · rintro ⟨z,hz,he⟩
    have hd : X-C c ∣ z-p := dvd_iff_isRoot.mpr (by simp [IsRoot.def,he])
    obtain ⟨a,ha⟩ := hd
    have hs : a.natDegree ≤ D := by
      by_cases hn : a = 0
      · simp [hn]
      have hh : (z-p).natDegree ≤ D+1 := (natDegree_sub_le _ _).trans (max_le hz hp)
      rw [ha,natDegree_mul (X_sub_C_ne_zero c) hn,natDegree_X_sub_C] at hh
      omega
    refine ⟨⟨a,hs⟩,Subtype.ext ?_⟩
    change p + (X-C c)*a = z
    rw [← ha]; abel

theorem leading_error {d : ℕ} (p r : K[X]) (hd : p.coeff d ≠ 0)
    (hr : r.natDegree < d) : p-r ≠ 0 := by
  intro he
  apply hd
  rw [sub_eq_zero.mp he]
  exact coeff_eq_zero_of_natDegree_lt hr
end PSI
