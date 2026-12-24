import Keys41
noncomputable section
namespace PSI.Reduction41
open Cut39 Refine40
open scoped Classical
variable {N Id I J K S L R : Type} {U : Option N → Type} {V : Option (Option Id) → Type}
  [Field K] [Fintype K] [AddCommGroup L]

abbrev CutState (S I L K : Type) := Snap S I L K

structure Setup (I J K S L R Id : Type) [Field K] [Fintype K] where
  screen : Screen S K (Addr Id J) R
  program : Program (I → L) K I L S (Addr Id J) R
  side : Side K S (Addr Id J) R
  start : S
  pages : Private S (Snap S I L K) K Id J R
  close : Suffix S (Snap S I L K) K (Output I K) (Addr Id J) R

namespace Setup
variable (b : Setup I J K S L R Id)

def tail : Suffix S (Snap S I L K) K (Output I K) (Addr Id J) R :=
  { b.close with trace := Snap.trace, raw := Snap.raw }

def idealTotal (embed : L → K) (c : K) :=
  total b.side.isLeft embed (fun _ => c) (S:=S) (I:=I)

/-- Extension of the checked honest output to all syntactic records.
Only used in the protected game. -/
def complement (embed : L → K) (c : K) (d : I → L) (w : K) (p : Snap S I L K) :=
  b.idealTotal embed c d w p - p.raw

theorem onChecked [CharP K 2] {embed : L → K} {d : I → L} {c w : K} {s : S}
    {p r : Ports I K L} {q f : I → K}
    (h : Checked b.side.isLeft embed (fun _ => c) d w s p r q f) :
    b.complement embed c d w (snap p s) = reference r := by
  unfold complement idealTotal
  rw [← authenticated h,add_sub_cancel_right]

def run (hc : Fintype.card K = 2^128) :=
  protocol hc b.screen b.program b.side b.start

variable [Fintype Id] [Fintype I]

def onTape (hc : Fintype.card K = 2^128) (embed : L → K) (c : K) (d : I → L)
    (x : Id → Word) (w k : K) :=
  (b.run hc k).real d w k (fun z =>
    realPay b.tail (b.complement embed c) d w (put b.pages x w z))

def simulate (hc : Fintype.card K = 2^128) (embed : L → K) (c : K) (d dummy : I → L) :=
  avg (fun v => wired b.pages (b.run hc) dummy
    (simPay b.tail (b.idealTotal embed c) (b.complement embed c) d dummy v))

set_option maxHeartbeats 750000 in
theorem compare (hc : Fintype.card K = 2^128) (embed : L → K) (c : K) (d dummy : I → L)
    (n : ℕ) (h : Limit b.tail (b.idealTotal embed c) d n) :
    |avg (fun x => avg (fun w => avg (b.onTape hc embed c d x w))) -
      b.simulate hc embed c d dummy| ≤ 2*(prefixPrice K+n/(2:ℝ)^128) :=
  delivery b.pages b.tail (b.run hc) (bothSides hc _ _ _ _) (b.idealTotal embed c)
    (b.complement embed c) d dummy n h (fun _ _ p => sub_add_cancel _ p.raw)

end Setup

variable [Fintype Id] [Fintype I] [Fintype N] [∀ i, Fintype (U i)] [∀ j, Fintype (V j)]

abbrev Make (U : Option N → Type) (V : Option (Option Id) → Type)
    (I J K S L R : Type) [Field K] [Fintype K] :=
  Tape U V → Tape U V → Row U → Setup I J K S L R Id

def issued (hc : Fintype.card K = 2^128) (e : Word ≃ K) (embed : L → K)
    (ds : Option N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Make U V I J K S L R) (d : I → L) :=
  let π := both ds ur vs wr
  avg (fun r => avg (fun x : Hidden U V =>
    let t := x.2+r.1.2
    let z := π r
    (start r z (x.1+r.1.1)).onTape hc embed (e (z.2.1.1 none)) d
      (fun i => t (some (some i))) (e (t none)) (e (t (some none)))))

def simulated (hc : Fintype.card K = 2^128) (e : Word ≃ K) (embed : L → K)
    (ds : Option N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Make U V I J K S L R) (d dummy : I → L) :=
  let π := both ds ur vs wr
  avg (fun c : K => avg (fun z =>
    let target := injectKey z (e.symm c)
    avg (fun y => (start (π.symm target) target y).simulate hc embed c d dummy)))

/-- Post-issuance composition. Both orders, explicit corruption-key injection,
old-key filters, two kinds of stop, adaptive tables, and ideal delivery. -/
theorem reduction (hc : Fintype.card K = 2^128) (e : Word ≃ K) (embed : L → K)
    (ds : Option N → Word) (ur : Row V) (vs : Matrix U) (wr : Matrix V)
    (start : Make U V I J K S L R) (d dummy : I → L) (n : ℕ)
    (limit : ∀ r z y c, Limit (start r z y).tail ((start r z y).idealTotal embed c) d n) :
    |issued hc e embed ds ur vs wr start d -
      simulated hc e embed ds ur vs wr start d dummy| ≤ 2*(prefixPrice K+n/(2:ℝ)^128) := by
  let π := both ds ur vs wr
  let F := fun r z y => (start r z y).onTape hc embed (e (z.2.1.1 none)) d
  let G := fun z : Tape U V => avg (fun y =>
    (start (π.symm z) z y).simulate hc embed (e (z.2.1.1 none)) d dummy)
  have l : issued hc e embed ds ur vs wr start d =
      avg (fun z => avg (fun y => avg (fun x => avg (fun w => avg (F (π.symm z) z y x w))))) :=
    reindex e ds ur vs wr F
  have r : simulated hc e embed ds ur vs wr start d dummy = avg G := by
    rw [giveKey e G]
    apply avg_ext
    intro c
    apply avg_ext
    intro z
    unfold G
    have inj : e ((injectKey z (e.symm c)).2.1.1 none) = c := e.apply_symm_apply _
    rw [inj]
  rw [l,r]
  apply Sim.avg_gap
  intro z
  apply Sim.avg_gap
  intro y
  exact (start (π.symm z) z y).compare hc embed _ d dummy n (limit _ _ _ _)

end PSI.Reduction41
