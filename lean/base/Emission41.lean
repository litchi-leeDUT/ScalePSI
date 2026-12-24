import Restriction41

noncomputable section
namespace PSI.Issue41.AuditRows
open Finset Collide37
open scoped Classical
set_option maxRecDepth 4096
variable {m : ℕ} (a : AuditRows m) (z : Seed m 80)

def slope : Fin m → Bit :=
  if h : (a.free z).Nonempty then (a.delta h.choose).1 else 0

/-- Computed solely from frozen pairs and the answer to G. -/
def offset (i : Pos) (l : Fin m) : Bit :=
  if a.pass z i false then (a.row i false).1 l
  else (a.row i true).1 l - a.slope z l

def actual (d : DSeed) (x : Pos → Bool) (j : Fin 128) (l : Fin m) : Bit :=
  ∑ i, d (Toe37.addr i j) * (a.row i (x i)).1 l

def material (d : DSeed) (k : Key) (j : Fin 128) (l : Fin m) : Bit :=
  (∑ i, d (Toe37.addr i j) * a.offset z i l) + k j * a.slope z l

theorem aligned (same : ¬ heterogeneous a.delta (a.free z))
    (x : a.Accept z) (i : Pos) (l : Fin m) :
    (a.row i (x.val i)).1 l = a.offset z i l + code (x.val i) * a.slope z l := by
  have p := (mem_filter.mp x.property).2.2 i
  cases e : x.val i
  · rw [e] at p
    simp [offset,p,code]
  · rw [e] at p
    by_cases h : a.pass z i false
    · have f : i ∈ a.free z := mem_filter.mpr ⟨mem_univ _,h,p⟩
      have w : (a.free z).Nonempty := ⟨i,f⟩
      have eq : a.delta w.choose = a.delta i := by
        by_contra ne
        exact same ⟨_,w.choose_spec,i,f,ne⟩
      have hs : a.slope z = (a.delta i).1 := by
        unfold slope
        rw [dif_pos w,eq]
      simp [offset,code,h,hs,delta]
    · simp [offset,code,h]

theorem exactMaterial (same : ¬ heterogeneous a.delta (a.free z))
    (d : DSeed) (x : a.Accept z) :
    a.actual d x.val = a.material z d (compress d x.val) := by
  funext j l
  unfold actual material compress
  have key : (∑ i, code (x.val i) * d (Toe37.addr i j)) =
      ∑ i, d (Toe37.addr i j) * code (x.val i) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [key]
  exact Registration37.project (fun i => d (Toe37.addr i j)) (fun i => code (x.val i))
    (fun i => a.offset z i l) (fun i => (a.row i (x.val i)).1 l)
    (a.slope z l) (fun i => a.aligned z same x i l)

/-- Equality of unnormalized continuation mass including every body
column jointly, arbitrary post-audit tests, and empty acceptance. -/
theorem emit (same : ¬ heterogeneous a.delta (a.free z)) (d : DSeed)
    (full : d ∉ Toe37.badSeeds Bit 128 (a.free z))
    (s : Key → (Fin 128 → Fin m → Bit) → ℝ) :
    (∑ x ∈ a.choicesOn z, s (compress d x) (a.actual d x)) =
    ((a.choicesOn z).card : ℝ) * avg (fun k => s k (a.material z d k)) := by
  by_cases h : (a.choicesOn z).Nonempty
  · let b : a.Accept z := ⟨h.choose,h.choose_spec⟩
    letI : Nonempty (a.Accept z) := ⟨b⟩
    let f := fun x => s (compress d x) (a.actual d x)
    have e : avg (fun x : a.Accept z => f x.val) = avg (fun k => s k (a.material z d k)) := by
      refine Eq.trans (avg_ext ?_) (a.distribution z b d full (fun k => s k (a.material z d k)))
      intro x
      unfold f
      rw [a.exactMaterial z same d x]
    rw [← e,avg]
    change (∑ x ∈ a.choicesOn z, f x) = _
    rw [← Finset.sum_attach (a.choicesOn z) f]
    have hc : Fintype.card (a.Accept z) = (a.choicesOn z).card := Fintype.card_coe _
    rw [hc,mul_div_cancel₀ _ (show ((a.choicesOn z).card : ℝ) ≠ 0 by exact_mod_cast (card_pos.mpr h).ne')]
    rfl
  · simp [not_nonempty_iff_eq_empty.mp h]

end PSI.Issue41.AuditRows
