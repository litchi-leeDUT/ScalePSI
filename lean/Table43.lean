import Pipeline39

noncomputable section
namespace PSI.Table43
open Cut39
open scoped Classical

/-- One factor of U and one of T per column. Rows count retained words,
including guard rows. X and J are the kept and unprojected arrays. -/
structure Layout (K : Type) [Field K] [Fintype K] (cols rows : ℕ) where
  U : Type
  X : Type
  T : Type
  J : Type
  [fu : Fintype U]
  [nu : Nonempty U]
  [ax : AddCommGroup X]
  [fx : Fintype X]
  [at' : AddCommGroup T]
  [ft : Fintype T]
  [aj : AddCommGroup J]
  [fj : Fintype J]
  P : U → J →+ X
  g : U → T →+ J
  pack : U → X × T ≃ J
  law : ∀ u x t, P u (pack u (x,t)) = x
  valid : PSI.Valid P g (1/(Fintype.card K : ℝ)) (1/(Fintype.card K : ℝ)^65)
  tailSize : Fintype.card T = (Fintype.card K)^cols
  keepSize : Fintype.card X = (Fintype.card K)^rows
  dirSize : Fintype.card U = (Fintype.card K)^rows
attribute [instance] Layout.fu Layout.nu Layout.ax Layout.fx Layout.at'
  Layout.ft Layout.aj Layout.fj

variable {K : Type} [Field K] [Fintype K] {n r : ℕ}
namespace Layout

def empty (K : Type) [Field K] [Fintype K] : Layout K 0 0 where
  U := Unit
  X := Fin 0 → K
  T := Fin 0 → K
  J := Fin 0 → K
  P := fun _ => AddMonoidHom.id _
  g := fun _ => 0
  pack := fun _ => ⟨Prod.fst,fun x => (x,0),fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  law := fun _ _ _ => rfl
  valid := empty_valid _ _
  tailSize := by simp
  keepSize := by simp
  dirSize := by simp

def joinPack (l : Layout K n r) {h : ℕ} (v : (Fin h → K) × l.U) :
    ((Fin h → K) × l.X) × (K × l.T) ≃ ((Fin h → K) × K) × l.J where
  toFun z := ((z.1.1 + z.2.1 • v.1,z.2.1),l.pack v.2 (z.1.2,z.2.2))
  invFun z := ((z.1.1 - z.1.2 • v.1,((l.pack v.2).symm z.2).1),
    z.1.2,((l.pack v.2).symm z.2).2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

def cons (l : Layout K n r) (h : ℕ) (hh : 65 ≤ h) : Layout K (n+1) (r+h) where
  U := (Fin h → K) × l.U
  X := (Fin h → K) × l.X
  T := K × l.T
  J := ((Fin h → K) × K) × l.J
  P := appendP l.P
  g := appendG l.g
  pack := joinPack l
  law := by
    intro v x t
    apply Prod.ext
    · exact add_sub_cancel_right x.1 (t.1 • v.1)
    · exact l.law v.2 x.2 t.2
  valid := valid_cons l.P l.g _ l.valid (column_size h hh)
  tailSize := by rw [Fintype.card_prod, l.tailSize, pow_succ, mul_comm]
  keepSize := by simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,l.keepSize,pow_add,mul_comm]
  dirSize := by simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,l.dirSize,pow_add,mul_comm]

def extend (l : Layout K n r) (h : ℕ) (hh : 65 ≤ h) :
    (m : ℕ) → Layout K (n+m) (r+m*h)
  | 0 => by simpa using l
  | m+1 => by
    rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
    exact (extend l h hh m).cons h hh

theorem rawSize (l : Layout K n r) : Fintype.card l.J = (Fintype.card K)^(r+n) := by
  let u : l.U := Classical.arbitrary _
  rw [← Fintype.card_congr (l.pack u), Fintype.card_prod, l.keepSize, l.tailSize,pow_add]

def whole (K : Type) [Field K] [Fintype K] : Layout K 234496 15359488 :=
  (((empty K).extend 66 (by decide) (512*229)).extend 65 (by decide) (512*229))

theorem rawCount (l : Layout K 234496 15359488) :
    Fintype.card l.J = (Fintype.card K)^15593984 := by
  have h := l.rawSize
  rw [show 15359488+234496=15593984 by decide] at h
  exact h

theorem allColumns (K : Type) [Field K] [Fintype K] :
    let l := whole K
    Fintype.card l.J = (Fintype.card K)^15593984 ∧
    Fintype.card l.U = (Fintype.card K)^15359488 ∧
    PSI.Valid l.P l.g (1/(Fintype.card K : ℝ)) (1/(Fintype.card K : ℝ)^65) :=
  ⟨(whole K).rawCount,(whole K).dirSize,(whole K).valid⟩

def project {S Q R : Type} (l : Layout K 234496 15359488)
    (F : S → l.J →+ l.J) (target : S → l.U → l.X)
    (stop : S → l.U × l.J → S × (Q → R)) (reply : S → l.U × l.X → S) :
    Cut39.Project K S Q R where
  U := l.U
  X := l.X
  T := l.T
  J := l.J
  P := l.P
  g := l.g
  pack := l.pack
  law := l.law
  valid := l.valid
  cols := l.tailSize
  keep := l.keepSize
  raw := l.rawCount
  F := F
  target := target
  reply := reply
  stop := stop

theorem affineTest (l : Layout K n r) (f : l.J →+ l.J) (c : l.J)
    (d : l.U → l.X) (score : l.U → l.X → ℝ)
    (bound : ∀ u x, score u x ∈ Set.Icc (0:ℝ) 1) :
    |avg (fun u => avg (fun x => one (l.P u (f x + c)) (d u) * score u (l.P u x))) -
      avg (fun u => prob (fun x => l.P u (f x + c)) (d u) * avg (score u))| ≤
      1/(Fintype.card K : ℝ)/2 + 1/(Fintype.card K : ℝ)^65 := by
  have h := bob_games l.P l.g l.valid (by positivity) (by positivity) f
    (fun u => d u - l.P u c) score bound
  simpa only [prob,one,map_add,eq_sub_iff_add_eq] using h

end Layout
end PSI.Table43
