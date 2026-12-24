import Full41

noncomputable section
namespace PSI.Reduction41
open Polynomial Cut39
open scoped Classical
variable {I G J K L S : Type} [Field K]

/-- Specialize the bivariate identity along a line through (z,g).
All identities below are polynomial identities, not equality at a sample. -/
def lineAt (z g j : K) : K[X] := C z + C (j-g) * X

theorem lineEq (z g j y : K) :
    lineAt z g j - C y = 0 ↔ j = g ∧ z = y := by
  constructor
  · intro h
    have h0 := congrArg (eval (0:K)) h
    have h1 := congrArg (eval (1:K)) h
    simp [lineAt,sub_eq_zero] at h0 h1
    subst y
    exact ⟨by linear_combination h1,rfl⟩
  · rintro ⟨rfl,rfl⟩
    simp [lineAt]

theorem bucketTerm (z g j : K) (p : K[X]) (one : p.eval 0 = 1) :
    p.comp (lineAt z g j) = 0 ↔ j = g ∧ p.eval z = 0 := by
  by_cases eq : j = g
  · subst j
    simp [lineAt,comp_C]
  · have h : p.comp (lineAt z g j) ≠ 0 := by
      intro e
      let t := (-z)/(j-g)
      have u : (lineAt z g j).eval t = 0 := by
        simp [lineAt,t,mul_div_cancel₀ _ (sub_ne_zero.mpr eq)]
      have v := congrArg (eval t) e
      simp [eval_comp,u,one] at v
    simp [eq,h]

variable [Fintype J] [Fintype G] [Fintype I]

/-- A specialization at the ith RHS factor pins the value at the same
label on the left, even when repeated payloads include many padding ones. -/
theorem pinned (tag : J → K) (inj : Function.Injective tag)
    (σ : Equiv.Perm J) (a b : J → K)
    (matchPoly : ∀ z g : K,
      (∏ j, (lineAt z g (tag (σ j)) - C (a j))) =
      ∏ j, (lineAt z g (tag j) - C (b j))) (i : J) :
    a i = b (σ i) := by
  have hit := matchPoly (b (σ i)) (tag (σ i))
  have zer : (∏ j, (lineAt (b (σ i)) (tag (σ i)) (tag j) - C (b j))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (σ i)) ((lineEq ..).mpr ⟨rfl,rfl⟩)
  obtain ⟨j,_,e⟩ := Finset.prod_eq_zero_iff.mp (hit.trans zer)
  obtain ⟨ht,hb⟩ := (lineEq ..).mp e
  have ji := σ.injective (inj ht)
  subst j
  exact hb.symm

theorem bucketZero (lab : G → K) (inj : Function.Injective lab)
    (p : G → K[X]) (one : ∀ h, (p h).eval 0 = 1)
    (lo hi : K → G) (ys : I → K) (unit : K) (nz : unit ≠ 0)
    (matchPoly : ∀ z g : K, (∏ h, (p h).comp (lineAt z g (lab h))) =
      C unit * ∏ j, ((lineAt z g (lab (lo (ys j))) - C (ys j)) *
                      (lineAt z g (lab (hi (ys j))) - C (ys j))))
    (z : K) (h : G) (place : h = lo z ∨ h = hi z) :
    (p h).eval z = 0 ↔ ∃ j, z = ys j := by
  have lhs : (∏ a, (p a).comp (lineAt z (lab h) (lab a))) = 0 ↔ (p h).eval z = 0 := by
    constructor
    · intro e
      obtain ⟨a,_,f⟩ := Finset.prod_eq_zero_iff.mp e
      obtain ⟨u,v⟩ := (bucketTerm _ _ _ _ (one a)).mp f
      rwa [inj u] at v
    · exact fun e => Finset.prod_eq_zero (Finset.mem_univ h)
        ((bucketTerm _ _ _ _ (one h)).mpr ⟨rfl,e⟩)
  rw [← lhs,matchPoly,mul_eq_zero,Finset.prod_eq_zero_iff]
  have cn : C unit ≠ 0 := C_ne_zero.mpr nz
  constructor
  · rintro (e|⟨j,_,e⟩)
    · contradiction
    rcases mul_eq_zero.mp e with u|u <;> exact ⟨j,((lineEq ..).mp u).2⟩
  · rintro ⟨j,rfl⟩
    right
    refine ⟨j,Finset.mem_univ _,?_⟩
    rw [mul_eq_zero,lineEq,lineEq]
    rcases place with rfl|rfl
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩

end PSI.Reduction41
