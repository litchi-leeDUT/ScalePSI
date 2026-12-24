import Projection39

noncomputable section
namespace PSI.Cut39
open scoped Classical
variable {K : Type} [Field K] [Fintype K]

lemma baseLayout : HasLayout K 0 0 0 := by
  let V := Fin 0 → K
  refine ⟨V,V,V,V,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,
    fun _ => AddMonoidHom.id V, fun _ => (0 : V →+ V),
    fun _ => ⟨fun _ => 0,fun _ => (0,0),fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, ?_, empty_valid _ _, ?_, ?_, ?_⟩
  · intros; exact Subsingleton.elim _ _
  all_goals simp [V]

def packCons {X T R : Type} (pack : X × T ≃ R)
    (V : Type) [AddCommGroup V] [Module K V] (u : V) :
    (V × X) × (K × T) ≃ (V × K) × R where
  toFun q := ((q.1.1 + q.2.1 • u,q.2.1),pack (q.1.2,q.2.2))
  invFun q := ((q.1.1 - q.1.2 • u,(pack.symm q.2).1),(q.1.2,(pack.symm q.2).2))
  left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩;simp
  right_inv := by rintro ⟨⟨_,_⟩,_⟩;simp

set_option maxHeartbeats 750000 in
lemma extendLayout {m n c h : ℕ} (prev : HasLayout K m n c) (hh : 65 ≤ h) :
    HasLayout K (h+m) (1+n) (h+1+c) := by
  obtain ⟨U,X,T,R,iU,nU,aX,iX,aT,iT,aR,iR,P,g,pack,law,val,ex,et,er⟩ := prev
  let V := Fin h → K
  refine ⟨V × U,V × X,K × T,(V × K) × R,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    appendP (K:=K) P,appendG g,fun u => packCons (pack u.2) V u.1,?_,
    valid_cons P g _ val (column_size h hh),?_,?_,?_⟩
  · rintro ⟨u,v⟩ ⟨x,y⟩ ⟨k,t⟩
    exact Prod.ext (show (x+k • u) - k • u = x from add_sub_cancel_right _ _) (law v y t)
  · simp only [V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ex,pow_add]
  · simp only [Fintype.card_prod,et,pow_add,pow_one]
  · simp only [V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,er,pow_add,pow_one]

lemma extendMany {m n c : ℕ} (prev : HasLayout K m n c)
    (h : ℕ) (hh : 65 ≤ h) (count : ℕ) :
    HasLayout K (h*count+m) (count+n) ((h+1)*count+c) := by
  induction count with
  | zero => simpa
  | succ i ih =>
    simpa only [Nat.mul_succ,Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      Nat.succ_eq_add_one] using extendLayout ih hh

theorem graph65536 :
    HasLayout K 15359488 234496 15593984 := by
  have a := extendMany (baseLayout (K:=K)) 65 le_rfl (512*229)
  have b := extendMany a 66 (by decide) (512*229)
  rw [show 66*(512*229)+(65*(512*229)+0)=15359488 by decide,
      show 512*229+(512*229+0)=234496 by decide,
      show (66+1)*(512*229)+((65+1)*(512*229)+0)=15593984 by decide] at b
  exact b
end PSI.Cut39
