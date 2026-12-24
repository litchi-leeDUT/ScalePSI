import Oracle39
noncomputable section
namespace PSI.Cut39
variable {A D S P Q R K I L : Type} [Field K] [Fintype K] [AddCommGroup L]

theorem measureScale {e : (A → ℝ) → ℝ} {m : ℝ} (h : Measure A e m)
    (f : A → ℝ) (v : ℝ) : e (fun a => v*f a) = v*e f := by
  induction h with
  | atom => rfl
  | scale _ _ _ ih => simp only [ih]; ring
  | add _ _ ih jh => simp only [ih,jh,mul_add]
  | mean _ _ _ ih => simp_rw [ih,mul_avg]

def success (s : P → (Q → R) → ℝ) (v : Result S P Q R) : ℝ :=
  match v.1 with
  | .halt _ => 0
  | .ready p => s p v.2

/-- Exact factorization on a subprobability. No conditioning on an
   event of unknown (or zero) probability. P contains both x_C and C0. -/
theorem independentLive (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) (s : S)
    (keyTest : K → ℝ) (viewTest : Snap S I L K → (Q → R) → ℝ) :
    let E := full hc b side s
    scoreCore E (fun w y => keyTest w * success viewTest y) =
      avg keyTest * E.core (success viewTest) := by
  intro E
  have prob : Measure _ E.core 1 := commonProbability hc b side s
  unfold scoreCore
  simp_rw [measureScale prob (success viewTest),avg_mul]

theorem realJointEvent (hc : Fintype.card K = 2^128) (b : Backend D K I L S Q R)
    (side : Shift K S Q R ⊕ Project K S Q R) (s : S) (d : D)
    (keyTest : K → ℝ) (viewTest : Snap S I L K → (Q → R) → ℝ)
    (hk : Safe keyTest) (hv : ∀ v, Safe (viewTest v)) :
    let E := full hc b side s
    |scoreReal E d (fun w y => keyTest w * success viewTest y) -
      avg keyTest * E.core (success viewTest)| ≤ prefixPrice K := by
  intro E
  rw [← show scoreCore E (fun w y => keyTest w * success viewTest y) =
      avg keyTest * E.core (success viewTest) from independentLive hc b side s keyTest viewTest]
  apply cut E (derive (completeDerivation hc b side s)) d
  intro w v
  have hs : UnitScore (success viewTest v) := by
    unfold success
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact hv _ _
  exact ⟨mul_nonneg (hk w).1 hs.1,
    (mul_le_of_le_one_right (hk w).1 hs.2).trans (hk w).2⟩

omit [Field K] [Fintype K] in
theorem haltedNoReveal (x : S) (t : Q → R)
    (run : ScalePSI38.Cut S P K → Sim.Query Q R ℝ) (w w' : K) :
    post run w (.halt x,t) = post run w' (.halt x,t) := rfl

omit [Field K] in
theorem queryPrice (hc : Fintype.card K = 2^128) :
    prefixPrice K + ((2^40 : ℕ) : ℝ)/(Fintype.card K : ℝ) < 462 / (10:ℝ)^21 := by
  norm_num [prefixPrice,fee,toll,hc]
end PSI.Cut39
