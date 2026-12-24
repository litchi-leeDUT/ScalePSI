import Projection
noncomputable section
namespace PSI
open scoped Classical
variable {K A V : Type} [Field K] [Fintype K] [AddCommGroup V] [Fintype V]
  [Module K V] [AddCommGroup A] [Fintype A]

def spare (p : V × K) : V × K := (p.2 • p.1, p.2)

omit [Fintype K] in
lemma scale_average (h : V → ℝ) (t : K) (ht : t ≠ 0) :
    avg (fun x => h (t • x)) = avg h := by
  let e : V ≃ V := ⟨fun u => t • u,fun u => t⁻¹ • u,fun u => inv_smul_smul₀ ht u,
     fun u => smul_inv_smul₀ ht u⟩
  exact avg_equiv e h

lemma spare_mean (φ : V × K → ℝ) :
    avg (fun p => φ (spare p)) =
      avg φ + (φ (0,0) - avg (fun v => φ (v,0))) / Fintype.card K := by
  have hs (t : K) :
      avg (fun u => φ (t • u,t)) =
      avg (fun u => φ (u,t)) +
       (if 0=t then φ (0,0) - avg (fun v => φ (v,0)) else 0) := by
    by_cases h : t = 0
    · subst t; simp
    · rw [if_neg (Ne.symm h),add_zero]
      exact scale_average (fun u => φ (u,t)) t h
  rw [show avg (fun p => φ (spare p)) = avg (fun u => avg (fun t : K => φ (t • u,t))) from
        avg_prod (fun u (t : K) => φ (t • u,t)),
      avg_swap (fun u (t : K) => φ (t • u,t))]
  simp_rw [hs]
  rw [avg_add,avg_same,avg_swap (fun t u => φ (u,t)),← avg_prod (fun u t => φ (u,t))]

variable {P : (V × K) × A → Prop}
omit [Module K V] in
lemma density_zero (S : V × K → Prop) (hs : SubTest S) :
    density S ≤ density (section0 S) := by
  rw [split_density hs]
  exact mul_le_of_le_one_right (density_ge _) (density_le _)

omit [Fintype A] [Module K V] in
lemma slice_loss (h : SubTest P) (y : A) :
    hit P ((0,0),y) - avg (fun v => hit P ((v,0),y)) ≤ 1 - density (section0 P) := by
  by_cases h0 : P ((0,0),y)
  · rw [show hit P ((0,0),y) = 1 from if_pos h0]
    apply sub_le_sub_left
    have hp (v : V) : P ((v,0),y) ↔ P ((v,0),0) := by
      simpa only [section0, Prod.mk_zero_zero, add_zero] using
        translate h (v,0) (0,0) y h0
    apply (density_zero _ (sub0 h)).trans
    apply le_of_eq
    apply avg_ext
    intro v
    simp only [section0,hit,hp]
  · rw [show hit P ((0,0),y) = 0 from if_neg h0]
    exact (sub_nonpos.mpr (avg_nonneg (fun _ => hit_ge _ _))).trans
      (sub_nonneg.mpr (density_le _))

omit [Fintype A] in
lemma spare_slice (h : SubTest P) (y : A) :
    avg (fun p => hit P (spare p,y)) ≤ density (section0 P) * hit (project P) y +
       (1-density (section0 P)) * (1 / (Fintype.card K : ℝ)) := by
  rw [spare_mean (fun z => hit P (z,y)), slice h y, ← mul_div_assoc, mul_one]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (slice_loss h y) (by positivity))

lemma mix_cons {R : Type} [Fintype R] [Nonempty R] (g : R → A)
    (hg : Mix g (1 / (Fintype.card K : ℝ))) :
    Mix (fun z : (V × K) × R => (spare z.1,g z.2)) (1 / (Fintype.card K : ℝ)) := by
  intro P h
  rw [avg_prod (fun p r => hit P (spare p,g r)),avg_swap (fun p r => hit P (spare p,g r))]
  refine (avg_mono (fun r => spare_slice h (g r))).trans ?_
  rw [avg_add,mul_avg,avg_const,split_density h]
  have hl := mul_le_mul_of_nonneg_left (hg _ (subProject h)) (density_ge (section0 P))
  linarith

lemma mix_id (δ : ℝ) (hd : 0 ≤ δ) : Mix (fun a : A => a) δ := by
  intro P _
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (density_le _)) hd)
end PSI
