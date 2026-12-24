import Issue41
noncomputable section
namespace PSI.Issue41
open Finset Collide37
open scoped Classical

abbrev Pos := Fin 208
abbrev Tag := Fin 80 → ZMod 2
variable {m : ℕ}

structure AuditRows (m : ℕ) where
  row : Pos → Bool → Row m 80
  g : Seed m 80 → Tag
  answer : Seed m 80 → Pos → Tag
  complete : Seed m 80 → Bool

namespace AuditRows
variable (a : AuditRows m)
def delta (i : Pos) := a.row i true - a.row i false

def pass (z : Seed m 80) (i : Pos) (b : Bool) :=
  syndrome z (a.row i b) = a.answer z i + (if b then a.g z else 0)

def free (z : Seed m 80) := univ.filter (fun i => a.pass z i false ∧ a.pass z i true)
def choicesOn (z : Seed m 80) :=
  univ.filter (fun x : Pos → Bool => a.complete z ∧ ∀ i, a.pass z i (x i))

theorem freeTag (z : Seed m 80) (i : Pos) (h : i ∈ a.free z) :
    syndrome z (a.delta i) = a.g z := by
  have u := (mem_filter.mp h).2
  simp only [pass,Bool.false_eq_true,↓reduceIte,add_zero] at u
  have lin (x y : Row m 80) : syndrome z (x-y) = syndrome z x - syndrome z y := by
    funext j
    simp only [syndrome,Prod.fst_sub,Prod.snd_sub,Pi.add_apply,Pi.sub_apply,
      Toe37.imageMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,sub_mul,sum_sub_distrib]
    abel
  rw [delta,lin,u.1,u.2,add_sub_cancel_left]

set_option maxRecDepth 4096 in
theorem force (z : Seed m 80) (x : Pos → Bool) (hx : x ∈ a.choicesOn z)
    (y : Pos → Bool) (hy : y ∈ a.choicesOn z) (i : Pos) (hi : i ∉ a.free z) : x i = y i := by
  unfold choicesOn at hx hy
  rw [mem_filter] at hx hy
  have px := hx.2.2 i
  have py := hy.2.2 i
  have no : ¬(a.pass z i false ∧ a.pass z i true) :=
    fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  cases e : x i <;> cases f : y i
  · rfl
  · rw [e] at px
    rw [f] at py
    exact (no ⟨px,py⟩).elim
  · rw [e] at px
    rw [f] at py
    exact (no ⟨py,px⟩).elim
  · rfl

/-- An arbitrary answer after G, including refusal. D is drawn after
the reply. The factor 2^335 is the effective compression seed count. -/
theorem acceptedBad :
    2^80 * (∑ z, ((if heterogeneous a.delta (a.free z) then (a.choicesOn z).card else 0) * 2^335 +
        (a.choicesOn z).card * (Toe37.badSeeds (ZMod 2) 128 (a.free z)).card)) ≤
      4 * 2^208 * Fintype.card (Seed m 80) * 2^335 :=
  audit a.delta a.free a.choicesOn a.force
    (fun z i hi j hj => (a.freeTag z i hi).trans (a.freeTag z j hj).symm)

end AuditRows
end PSI.Issue41
