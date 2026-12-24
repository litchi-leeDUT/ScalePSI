import Rows41
import Blocks
noncomputable section
namespace PSI.Issue41
open Finset
open scoped Classical

variable {E : Type} [Field E] {d k : ℕ}

def projected (F : Finset (Fin d)) (z : Fin (d+k-1) → E) :
    (↥F → E) →ₗ[E] (Fin k → E) where
  toFun u j := ∑ i : ↥F, u i * z (Toe37.addr i.val j)
  map_add' a b := by funext j; simp [add_mul,sum_add_distrib]
  map_smul' a b := by funext j; simp [mul_assoc,mul_sum]

theorem freeOnto [Fintype E] [DecidableEq E] (F : Finset (Fin d)) (z : Fin (d+k-1) → E)
    (good : z ∉ Toe37.badSeeds E k F) :
    Function.Surjective (projected F z) := by
  rw [← LinearMap.dualMap_injective_iff]
  apply (injective_iff_map_eq_zero _).mpr
  intro l hl
  let c := fun j : Fin k => l (Pi.single j 1)
  have eval (x : Fin k → E) : l x = ∑ j, c j * x j := by
    have decomp : (∑ j : Fin k, x j • (Pi.single j 1 : Fin k → E)) = x := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      l x = l (∑ j : Fin k, x j • (Pi.single j 1 : Fin k → E)) := congrArg l decomp.symm
      _ = _ := by
        rw [map_sum]
        exact sum_congr rfl (fun j _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have hc : c = 0 := by
    apply Classical.byContradiction
    intro ne
    apply good
    refine mem_biUnion.mpr ⟨c,mem_erase.mpr ⟨ne,mem_univ _⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    funext i
    have eq : l (projected F z (Pi.single i 1)) = 0 := by
      change ((projected F z).dualMap l) (Pi.single i 1) = 0
      rw [hl]; rfl
    rw [eval] at eq
    have col (j : Fin k) : projected F z (Pi.single i 1) j = z (Toe37.addr i.val j) := by
      simp [projected,Pi.single_apply,ite_mul]
    simp_rw [col] at eq
    exact eq
  apply LinearMap.ext
  intro x
  simp [eval,hc]

theorem uniformFree [Fintype E] [DecidableEq E] (F : Finset (Fin d)) (z : Fin (d+k-1) → E)
    (good : z ∉ Toe37.badSeeds E k F) (forced : Fin k → E) (test : (Fin k → E) → ℝ) :
    avg (fun u => test (projected F z u + forced)) = avg test := by
  exact (onto_uniform (projected F z).toAddMonoidHom (freeOnto F z good)
    (fun x => test (x+forced))).trans (avg_equiv (Equiv.addRight forced) test)

/-- In exponent coordinates of a prime-order group, every unmatched
branch gives a fresh group argument even given the common first output. -/
def branch (h b c : E) (indep : c ≠ b*h) : Equiv.Perm (E × E) where
  toFun r := (r.1+h*r.2,b*r.1+c*r.2)
  invFun z :=
    let v := (z.2-b*z.1)/(c-b*h)
    (z.1-h*v,v)
  left_inv := by
    rintro ⟨x,y⟩
    have hy : (b*x+c*y-b*(x+h*y))/(c-b*h)=y := by
      rw [div_eq_iff (sub_ne_zero.mpr indep)]; ring
    simp only [hy,add_sub_cancel_right]
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · exact sub_add_cancel _ _
    · dsimp
      field_simp [sub_ne_zero.mpr indep]
      ring

theorem unmatched [Fintype E] (h b c : E) (indep : c ≠ b*h) (s : E → E → ℝ) :
    avg (fun r : E × E => s (r.1+h*r.2) (b*r.1+c*r.2)) = avg (fun u => avg (s u)) :=
  (avg_equiv (branch h b c indep) (fun z => s z.1 z.2)).trans (avg_prod s)

theorem rerandomized [Fintype E] (h t x : E) (s : E → E → ℝ) :
    avg (fun r => s (r+t*x) (h*r+(h*t)*x)) = avg (fun a => s a (h*a)) := by
  rw [← avg_equiv (Equiv.addRight (t*x)) (fun a => s a (h*a))]
  apply avg_ext
  intro r
  simp [mul_add,mul_assoc]

end PSI.Issue41
