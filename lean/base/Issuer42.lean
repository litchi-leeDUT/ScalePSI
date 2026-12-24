import Body42
noncomputable section
namespace PSI.Window42
open Cut39
open scoped Classical

variable {X B T K : Type} [AddCommGroup X] [AddCommGroup B]
  [AddCommGroup T] [Field K]
abbrev Sys (X K T : Type) := X × K × T

/-- X = honest rows, K = disposable trial, T = fold tails, B = other
tree columns. All missing leaves are sampled together, before the
adversary sets the fold from visible corrections. The output includes
the translated private rows themselves, not only the public fold. -/
theorem verifierBlock [Fintype X] [Fintype B] [Fintype T] [Fintype K]
    (r : Sys X K T) (s : B) (enc : Sys X K T → B)
    (fold : B → X → K → T) (translate : B → T → K → X)
    (score : B → T → K → X → K → ℝ) :
    avg (fun w : Sys X K T × B => avg (fun a : K =>
      let out := holes r s enc w
      let (x,z,t) := out.1
      let c := out.2
      let u := fold c x z + t
      let d := z + a
      score c u d (x+translate c u d) z)) =
    avg (fun c => avg fun u => avg fun d => avg fun y => avg (score c u d y)) := by
  let f (v : Sys X K T) (c : B) :=
    avg fun a : K => let u := fold c v.1 v.2.1 + v.2.2
                     let d := v.2.1+a
                     score c u d (v.1+translate c u d) v.2.1
  refine Eq.trans (missingLeaves r s enc f) ?_
  apply avg_ext
  intro c
  rw [avg_prod (fun x z => f (x,z) c)]
  have step (x : X) :
      avg (fun z => f (x,z) c) =
      avg (fun u => avg (fun d => avg (score c u d (x + translate c u d)))) := by
    rw [avg_prod (fun z t => f (x,z,t) c)]
    refine Eq.trans ?_ (trialAndFold (fold c) x
      (fun u d => score c u d (x+translate c u d)))
    apply avg_ext
    intro z
    exact (avg_prod (fun t a => score c (fold c x z+t) (z+a)
        (x+translate c (fold c x z+t) (z+a)) z)).symm
  simp_rw [step]
  rw [avg_swap]
  apply avg_ext
  intro u
  rw [avg_swap]
  apply avg_ext
  intro d
  exact rebase (translate c u d) (fun y => avg (score c u d y))

/-- A corrupt holder sees an arbitrary mixture e. After projection its
simulated tag uses only e, the intercept and the extracted row. -/
theorem holderColumn [CharP K 2] (m b k a d h f : K) :
    let e := b+k
    let tag := m+e*a
    (m+b*a)+h+k*d = (tag+h+f*(a+d))+(k+f)*(a+d) := by
  dsimp
  linear_combination -(a+d) * CharTwo.add_self_eq_zero f -
    a * CharTwo.add_self_eq_zero k

theorem anchorResidual [CharP K 2] (tag m a z d k : K) :
    (tag+k*z)+(m+k*a)+k*d = tag+m + k*(z+a+d) := by ring

/-- A fixed path may translate its own long key after the first window.
This shifts the one accumulated density; it cannot re-uniformize it. -/
theorem changeKey [Fintype K] (p : K → ℝ) (f : K) (score : K → ℝ) :
    avg (fun k => p k * score (k+f)) = avg (fun k => p (k-f) * score k) := by
  rw [← avg_equiv (Equiv.addRight f) (fun k => p (k-f) * score k)]
  simp
end PSI.Window42
