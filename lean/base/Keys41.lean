import Output41
import Transfer40
noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40
open scoped Classical
variable {N Id K : Type} {U : Option N → Type} {V : Option (Option Id) → Type}

/-- The corrupt key is injected into the targeted S-side projection before
inverting the masks. All unused coordinates stay in the joint sample. -/
def injectKey (z : Tape U V) (c : Word) : Tape U V :=
  (z.1,((fun j => j.elim c (fun i => z.2.1.1 (some i))),z.2.1.2),z.2.2)

def exchange (r : Tape U V × Word) : Tape U V × Word :=
  (injectKey r.1 r.2,r.1.2.1.1 none)

theorem back : Function.Involutive (exchange (U:=U) (V:=V)) := by
  rintro ⟨⟨h,⟨d,u⟩,m⟩,c⟩
  have z : (fun j : Option N => j.elim (d none) (fun i => d (some i))) = d := by
    funext j
    cases j <;> rfl
  simp only [exchange,injectKey,Option.elim_none,Option.elim_some,z]

/-- None is W, some none is the old key, some (some i) is a private page
difference. The old key is never sampled a second time. -/
def decodeKeys (e : Word ≃ K) :
    (Option (Option Id) → Word) ≃ (Id → Word) × K × K where
  toFun t := (fun i => t (some (some i)),e (t none),e (t (some none)))
  invFun z := fun j => j.elim (e.symm z.2.1)
    (fun l => l.elim (e.symm z.2.2) z.1)
  left_inv := by
    intro t
    funext j
    rcases j with _|(_|i) <;> simp
  right_inv := by intro z; simp

variable [Fintype N] [Fintype Id] [∀ i, Fintype (U i)] [∀ j, Fintype (V j)] [Fintype K]

theorem giveKey (e : Word ≃ K) (f : Tape U V → ℝ) :
    avg f = avg (fun c : K => avg (fun z => f (injectKey z (e.symm c)))) := by
  let a := (back (U:=U) (V:=V)).toPerm
  have h := avg_equiv a (fun z => f z.1)
  change avg (fun r : Tape U V × Word => f (injectKey r.1 r.2)) =
    avg (fun r : Tape U V × Word => f r.1) at h
  rw [avg_prod (fun z c => f (injectKey z c)), avg_prod (fun z (_ : Word) => f z),avg_swap] at h
  simp only [avg_const] at h
  rw [← avg_equiv e (fun c => avg (fun z => f (injectKey z (e.symm c))))]
  simpa only [Equiv.symm_apply_apply] using h.symm

theorem keyAverage (e : Word ≃ K) (score : (Id → Word) → K → K → ℝ) :
    avg (fun t : Option (Option Id) → Word =>
      score (fun i => t (some (some i))) (e (t none)) (e (t (some none)))) =
      avg (fun x => avg (fun w => avg (score x w))) := by
  refine (avg_equiv (decodeKeys e) (fun z => score z.1 z.2.1 z.2.2)).trans ?_
  rw [avg_prod (fun x (z : K × K) => score x z.1 z.2)]
  exact avg_ext (fun x => avg_prod (score x))

theorem reindex (e : Word ≃ K)
    (ds : Option N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (F : Tape U V → Tape U V → Row U → (Id → Word) → K → K → ℝ) :
    let π := both ds ur vs wr
    avg (fun r => avg (fun x : Hidden U V =>
      let t := x.2+r.1.2
      F r (π r) (x.1+r.1.1) (fun i => t (some (some i))) (e (t none)) (e (t (some none))))) =
    avg (fun z => avg (fun y => avg (fun i => avg (fun w => avg (F (π.symm z) z y i w))))) := by
  intro π
  let G := fun r z y (t : Option (Option Id) → Word) =>
    F r z y (fun i => t (some (some i))) (e (t none)) (e (t (some none)))
  exact (move π G).trans (avg_ext fun z => avg_ext fun y => keyAverage e (F (π.symm z) z y))

end PSI.Reduction41
