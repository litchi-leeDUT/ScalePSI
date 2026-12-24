import Independence39

/- Match actual draws before replacement to the continuation densities.
   These identities hold for each fixed key, including key zero. -/
noncomputable section
namespace PSI.Cut39
open scoped Classical
variable {K V B H : Type} [Field K] [CharP K 2] [Fintype K]
    [Fintype V] [AddCommGroup V] [Module K V] [DecidableEq B]

theorem actualDouble (s : K → K → ℝ) (w : K)
    (reject : K × K → ℝ) (next : K × K → ℝ) :
    avg (fun t => avg (fun b =>
      (1-s t b)*reject (t,b) + s t b * avg (fun u => next (u,b+t*u+w)))) =
    rej (fun y : K × K => s y.1 y.2) id reject +
      avg (fun y : K × K => density s w y.1 y.2 * next y) := by
  have H (u t : K) :
      avg (fun b => s t b * next (u,b+t*u+w)) =
      avg (fun e => s t (e+w+t • u) * next (u,e)) := by
    rw [← avg_equiv ((Equiv.addRight (t*u)).trans (Equiv.addRight w))
      (fun e => s t (e+w+t • u) * next (u,e))]
    apply avg_ext
    intro b
    change s t b * next (u,b+t*u+w) = s t (b+t*u+w+w+t • u) * next (u,b+t*u+w)
    rw [compressedCoordinate]
  unfold rej
  rw [splitPair,splitPair (fun y : K × K => density s w y.1 y.2 * next y)]
  simp only [avg_add, id_eq]
  rw [add_right_inj]
  simp_rw [← mul_avg]
  rw [avg3 (fun t b u => s t b * next (u,b+t*u+w))]
  apply avg_ext
  intro u
  simp_rw [H u]
  rw [avg_swap]
  simp only [density,avg_mul]

omit [Fintype K] in
theorem actualShift (wt : K → ℝ) (f d : V → B) (k : K)
    (reject next : V × V → ℝ) :
    avg (fun u => avg (fun b =>
      let a := wt k * one (f b) (d u)
      (1-a) * reject (u,b) + a * next (u,b+k • u))) =
    rej (prior wt f d k) (fun p => (p.1,p.2+k • p.1)) reject +
      avg (fun y => prior wt f d k y * next y) := by
  unfold rej
  rw [← avg_add,splitPair]
  apply avg_ext
  intro u
  rw [← shift_mean (fun x =>
    (1 - prior wt f d k (u,x)) * reject (u,x+k • u) + prior wt f d k (u,x)*next (u,x)) (k • u)]
  apply avg_ext
  intro b
  simp only [prior,shiftedCoordinate]

/- Selected authenticators are fixed once. Error at a wrong public
   opening specifies at most one point. -/
omit [Fintype K] [CharP K 2] in
theorem residualCandidate (c tag claimed actual : K) (h : actual + claimed ≠ 0) :
    Function.Injective (fun k => tag + (c+k)*(actual + claimed)) := by
  intro x y e
  exact add_left_cancel (mul_right_cancel₀ h (add_left_cancel e))
end PSI.Cut39
