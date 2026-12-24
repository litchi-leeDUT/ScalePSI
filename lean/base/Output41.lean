import Observer41
noncomputable section
namespace PSI.Reduction41
open Cut39
open scoped Classical

variable {D I S K L : Type} [Field K] [AddCommGroup L]

def lists (badA : Bool) (x d : I → L) : (I → L) × (I → L) :=
  if badA then (x,d) else (d,x)

def indicator (K : Type) [Field K] (xy : (I → L) × (I → L)) (i : I) : K :=
  if ∃ j, xy.1 i = xy.2 j then 1 else 0

abbrev Output (I K : Type) := I → K × K

def total (badA : Bool) (embed : L → K) (own : S → K)
    (d : I → L) (w : K) (p : Snap S I L K) : Output I K := fun i =>
  let xy := lists badA p.extracted d
  let z := embed (xy.1 i) * indicator K xy i
  (z,(own p.trace+w)*z)

omit [AddCommGroup L] in
theorem orderA (embed : L → K) (own : S → K) (d : I → L) (w : K) (p : Snap S I L K) (i : I) :
    (total true embed own d w p i).1 =
      if ∃ j, p.extracted i = d j then embed (p.extracted i) else 0 := by
  simp [total,lists,indicator]

omit [AddCommGroup L] in
theorem orderB (embed : L → K) (own : S → K) (d : I → L) (w : K) (p : Snap S I L K) (i : I) :
    (total false embed own d w p i).1 =
      if ∃ j, d i = p.extracted j then embed (d i) else 0 := by
  simp [total,lists,indicator]

/-- Local checks for an output multiplication. They do not mention
an equality of transcript distributions or even an output-share sum. -/
structure Checked (badA : Bool) (embed : L → K) (own : S → K) (d : I → L) (w : K)
    (s : S) (p r : Ports I K L) (q b : I → K) : Prop where
  wk : r.own = w
  ck : p.own = own s
  same : r.diff = p.diff
  agree : r.finalOpen = p.finalOpen
  owner : r.ownsConstant = !p.ownsConstant
  offset : ∀ i, p.diff i = embed ((lists badA (snap p s).extracted d).1 i)+q i
  flag : ∀ i, p.finalOpen i = indicator K (lists badA (snap p s).extracted d) i+b i
  vq : ∀ i, (p.q i).1 + (r.q i).1 = q i
  vb : ∀ i, (p.b i).1 + (r.b i).1 = b i
  vp : ∀ i, (p.qb i).1 + (r.qb i).1 = q i*b i
  mq : ∀ i, (p.q i).2 + (r.q i).2 = (p.own+r.own)*q i
  mb : ∀ i, (p.b i).2 + (r.b i).2 = (p.own+r.own)*b i
  mp : ∀ i, (p.qb i).2 + (r.qb i).2 = (p.own+r.own)*(q i*b i)

theorem authenticated [CharP K 2] {badA : Bool} {embed : L → K} {own : S → K}
    {d : I → L} {w : K} {s : S} {p r : Ports I K L} {q b : I → K}
    (h : Checked badA embed own d w s p r q b) :
    reference r + (snap p s).raw = total badA embed own d w (snap p s) := by
  rw [add_comm]
  funext i
  have z := publicPrivate p r i _ (q i) (b i) _ (congrFun h.same i) (congrFun h.agree i)
    h.owner (h.offset i) (h.flag i) (h.vq i) (h.vb i) (h.vp i) (h.mq i) (h.mb i) (h.mp i)
  rw [h.wk,h.ck] at z
  exact z

/-- On checked paths the simulator needs the virtual honest reference
and the virtual ideal total only. It never reads a corrupt memory slot. -/
theorem recover [CharP K 2] {badA : Bool} {embed : L → K} {own : S → K}
    {d : I → L} {w : K} {s : S} {p r : Ports I K L} {q b : I → K}
    (h : Checked badA embed own d w s p r q b) :
    total badA embed own d w (snap p s) - reference r = (snap p s).raw := by
  rw [← authenticated h,add_sub_cancel_left]

end PSI.Reduction41
