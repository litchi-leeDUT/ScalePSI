import Uniform41

noncomputable section
namespace PSI.Issue41
open Finset Collide37
open scoped Classical
abbrev Bit := ZMod 2
abbrev Key := Fin 128 → Bit
abbrev DSeed := Fin (208+128-1) → Bit

def code : Bool ≃ Bit where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv := by decide
  right_inv := by decide

def compress (d : DSeed) (x : Pos → Bool) : Key :=
  fun j => ∑ i, code (x i) * d (Toe37.addr i j)

set_option maxRecDepth 4096
namespace AuditRows
variable {m : ℕ} (a : AuditRows m) (z : Seed m 80)

abbrev Accept := ↥(a.choicesOn z)
abbrev Freedom := ↥(a.free z) → Bit
def read (x : a.Accept z) : a.Freedom z := fun i => code (x.val i.val)

/-- Restriction is injective and onto. The fixed rows and completeness
test are taken from one accepted vector, never from an independent trial. -/
theorem readBij (base : a.Accept z) : Function.Bijective (a.read z) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext i
    by_cases f : i ∈ a.free z
    · exact code.injective (congrFun h ⟨i,f⟩)
    · exact a.force z x.val x.property y.val y.property i f
  · intro u
    let t := fun i => if e : i ∈ a.free z then code.symm (u ⟨i,e⟩) else base.val i
    have mem : t ∈ a.choicesOn z := by
      have v := (mem_filter.mp base.property).2
      refine mem_filter.mpr ⟨mem_univ _,v.1,fun i => ?_⟩
      by_cases f : i ∈ a.free z
      · have q := (mem_filter.mp f).2
        cases t i
        · exact q.1
        · exact q.2
      · simpa [t,f] using v.2 i
    refine ⟨⟨t,mem⟩,?_⟩
    funext i
    simp [read,t,i.property]

theorem compression (x : a.Accept z) (d : DSeed) :
    compress d x.val = projected (a.free z) d (a.read z x) +
      (fun j => ∑ i ∈ (a.free z)ᶜ, code (x.val i) * d (Toe37.addr i j)) := by
  funext j
  let f := fun i => code (x.val i) * d (Toe37.addr i j)
  have eq : projected (a.free z) d (a.read z x) j = ∑ i ∈ a.free z, f i := by
    change (∑ i : ↥(a.free z), f i.val) = _
    exact Finset.sum_attach _ f
  rw [Pi.add_apply,eq]
  exact (sum_add_sum_compl (a.free z) f).symm

theorem distribution (base : a.Accept z) (d : DSeed)
    (full : d ∉ Toe37.badSeeds Bit 128 (a.free z)) (s : Key → ℝ) :
    avg (fun x : a.Accept z => s (compress d x.val)) = avg s := by
  let t : Key := fun j => ∑ i ∈ (a.free z)ᶜ, code (base.val i) * d (Toe37.addr i j)
  let e := Equiv.ofBijective (a.read z) (a.readBij z base)
  refine Eq.trans ?_ ((avg_equiv e (fun u => s (projected (a.free z) d u+t))).trans
    (uniformFree (a.free z) d full t s))
  apply avg_ext
  intro x
  rw [a.compression z x d]
  apply congrArg s
  change projected _ _ (a.read z x) + _ = projected _ _ (a.read z x) + t
  apply congrArg (_ + ·)
  funext j
  apply sum_congr rfl
  intro i hi
  rw [a.force z _ x.property _ base.property i (mem_compl.mp hi)]

end AuditRows
end PSI.Issue41
