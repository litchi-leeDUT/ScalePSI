import Adaptive42
noncomputable section
namespace PSI.Window42
open Cut39
open scoped Classical
variable {A B K X I O : Type} [AddCommGroup A] [AddCommGroup B] [Field K]

/-- Known leaves have fixed sums r,s. One missing leaf per tree.
A includes body, trial and fold tail of first-system columns. B packs
all other trees, including the complete second group. -/
def holes (r : A) (s : B) (encode : A → B) : Equiv.Perm (A × B) where
  toFun w := (r+w.1,s+w.2-encode (r+w.1))
  invFun z := (z.1-r,z.2+encode z.1-s)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

/-- Particularly, fixing all the redundant corrections leaves every
coordinate in the system body and its two sacrificial strips uniform. -/
theorem missingLeaves [Fintype A] [Fintype B] (r : A) (s : B) (encode : A → B)
    (f : A → B → ℝ) :
    avg (fun w : A × B => f (r+w.1) (s+w.2-encode (r+w.1))) =
    avg (fun z => avg (fun a => f a z)) :=
  ((avg_equiv (holes r s encode) (fun z => f z.1 z.2)).trans (avg_prod f)).trans (avg_swap f)

/-- At the chosen fold, the visible syndrome consumes the tail.
After seeing it the strategy can set its next packet arbitrarily.
The d packet consumes the anchor choice. -/
def tails (fold : X → K → A) (x : X) (trial : K) : Equiv.Perm (A × K) :=
  Equiv.prodCongr (Equiv.addLeft (fold x trial)) (Equiv.addLeft trial)

theorem trialAndFold [Fintype A] [Fintype K] (fold : X → K → A) (x : X)
    (f : A → K → K → ℝ) :
    avg (fun z => avg fun a : A × K => f (fold x z+a.1) (z+a.2) z) =
    avg (fun u => avg fun d => avg (f u d)) := by
  have h (z : K) :
      avg (fun a : A × K => f (fold x z+a.1) (z+a.2) z) =
      avg (fun u => avg fun d => f u d z) :=
    (avg_equiv (tails fold x z) (fun r => f r.1 r.2 z)).trans (avg_prod (fun a d => f a d z))
  simp_rw [h]
  rw [avg_swap]
  exact avg_ext fun _ => avg_swap _

/-- k is the anchor key, b the known mixed hole, e the actual message.
The trial tag difference includes the correction at the verifier's key. -/
theorem trialWord (k b e a z tag col : K) :
    (tag+b*z+e*z)+(col+k*a) = (tag+col+k*(z+a))+(e+b-k)*z := by ring

def mismatch (q d : K) (hd : d ≠ 0) : Equiv.Perm K where
  toFun z := q+d*z
  invFun v := (v-q)/d
  left_inv := by intro z; dsimp; rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hd]
  right_inv := by intro v; dsimp; rw [mul_div_cancel₀ _ hd]; abel

theorem hiddenTrial [Fintype K] (q d : K) (hd : d ≠ 0) (f : K → ℝ) :
    avg (fun z => f (q+d*z)) = avg f := avg_equiv (mismatch q d hd) f

/-- At any fixed public transcript, adding the translation to the
whole hidden body is a permutation, even for a transcript-selected d. -/
theorem rebase [Fintype A] (p : A) (f : A → ℝ) :
    avg (fun a => f (a+p)) = avg f := avg_equiv (Equiv.addRight p) f

/-- Restriction: image and kernel are separate uniform coordinates. -/
def sections (d : A →+ B) (j : B → A) (right : ∀ b, d (j b) = b) :
    A ≃ B × ↥d.ker where
  toFun a := (d a,⟨a-j (d a),by simp [AddMonoidHom.mem_ker,right]⟩)
  invFun z := z.2.val + j z.1
  left_inv := by intro a; exact sub_add_cancel _ _
  right_inv := by
    rintro ⟨b,⟨a,h⟩⟩
    have ha := AddMonoidHom.mem_ker.mp h
    simp [ha,right]

theorem imageKernel [Fintype A] [Fintype B] (d : A →+ B) (j : B → A)
    (right : ∀ b, d (j b) = b) [Fintype ↥d.ker] (f : B → A → ℝ) :
    avg (fun a => f (d a) (a-j (d a))) = avg (fun b => avg fun u : ↥d.ker => f b u.val) :=
  (avg_equiv (sections d j right) (fun r => f r.1 r.2.val)).trans
    (avg_prod (fun b (u : ↥d.ker) => f b u.val))

/-- Full observable likelihood is insensitive to the entire body
even for fixed keys and arbitrarily many revisits to one key ID. -/
theorem unchanged [Fintype K] [Fintype I] (t : Tree I K X O)
    (x y : X) (k : I → K) (f : O → ℝ) :
    t.raw x k f = t.raw y k f := by
  have h := (t.factorize x k f unitW).symm.trans (t.factorize y k f unitW)
  simpa only [unitWeight,one_mul] using h
end PSI.Window42
