import Uniform

/-! Adaptive, finite random-function experiments. The trace records *every*
query made before a programming point. The observer may continue querying. -/
noncomputable section
namespace PSI.Sim
open scoped Classical
open Finset
variable {A W S X : Type}

inductive Query (A W S : Type) where
  | done (s : S)
  | ask (a : A) (next : W → Query A W S)

def evaluate (h : A → W) : Query A W S → S
  | .done s => s
  | .ask a k => evaluate h (k (h a))

def logOf (h : A → W) : Query A W S → List A
  | .done _ => []
  | .ask a k => a :: logOf h (k (h a))

lemma replay (h h' : A → W) (p : Query A W S)
    (agree : ∀ a ∈ logOf h p, h' a = h a) :
    evaluate h' p = evaluate h p ∧ logOf h' p = logOf h p := by
  induction p with
  | done => exact ⟨rfl,rfl⟩
  | ask a next ih =>
    have ha := agree a (by simp [logOf])
    have t := ih (h a) (fun b hb => agree b (List.mem_cons_of_mem a hb))
    simp only [evaluate,logOf,ha,t.1,t.2,and_self]

def putAt (h : A → W) (a : A) (w : W) : A → W :=
  fun b => if b = a then w else h b

@[simp] lemma read_put (h : A → W) (a : A) (w : W) : putAt h a w a = w := by
  simp [putAt]

lemma put_back (h : A → W) (a : A) (w : W) :
    putAt (putAt h a w) a (h a) = h := by
  funext b
  by_cases hb : b = a <;> simp [putAt,hb]

lemma fresh_replay (p : Query A W S) (h : A → W) (a : A) (w : W)
    (fresh : a ∉ logOf h p) :
    evaluate (putAt h a w) p = evaluate h p ∧ logOf (putAt h a w) p = logOf h p := by
  apply replay
  intro b hb
  unfold putAt
  rw [if_neg (show b ≠ a from fun e => fresh (e ▸ hb))]

def swapAt (p : Query A W S) (addr : S → A) (r : (A → W) × W) : (A → W) × W :=
  let a := addr (evaluate r.1 p)
  if a ∈ logOf r.1 p then r else (putAt r.1 a r.2,r.1 a)

lemma swap_involution (p : Query A W S) (addr : S → A) :
    Function.Involutive (swapAt p addr) := by
  rintro ⟨h,w⟩
  change swapAt p addr (swapAt p addr (h,w)) = (h,w)
  by_cases hit : addr (evaluate h p) ∈ logOf h p
  · simp [swapAt,hit]
  · have hh := fresh_replay p h _ w hit
    simp only [swapAt,if_neg hit,hh.1,hh.2,put_back,read_put]

variable [Fintype A] [Fintype W] [Nonempty W]

def score (p : Query A W S) (addr : S → A) (obs : S → (A → W) → W → ℝ) :=
  avg (fun h => obs (evaluate h p) h (h (addr (evaluate h p))))

def patched (p : Query A W S) (addr : S → A) (obs : S → (A → W) → W → ℝ) :=
  avg (fun h => avg (fun w =>
    obs (evaluate h p) (putAt h (addr (evaluate h p)) w) w))

def prior (p : Query A W S) (addr : S → A) (h : A → W) : ℝ :=
  if addr (evaluate h p) ∈ logOf h p then 1 else 0

theorem adaptive_program (p : Query A W S) (addr : S → A)
    (obs : S → (A → W) → W → ℝ) (bounded : ∀ s h w, obs s h w ∈ Set.Icc (0:ℝ) 1) :
    |score p addr obs - patched p addr obs| ≤ avg (prior p addr) := by
  let view := fun r : (A → W) × W =>
    obs (evaluate r.1 p) r.1 (r.1 (addr (evaluate r.1 p)))
  let e := (swap_involution p addr).toPerm
  have he : score p addr obs = avg (fun h => avg (fun w => view (swapAt p addr (h,w)))) := by
    rw [← avg_prod (fun h w => view (swapAt p addr (h,w)))]
    change score p addr obs = avg (fun r => view (e r))
    rw [avg_equiv e]
    unfold view score
    rw [avg_prod (fun h (_ : W) => obs (evaluate h p) h (h (addr (evaluate h p))))]
    simp only [avg_const]
  rw [he,patched,← avg_sub]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro h
  rw [← avg_sub,← avg_const (A:=W) (prior p addr h)]
  refine (avg_abs_le _).trans (avg_mono ?_)
  intro w
  by_cases hit : addr (evaluate h p) ∈ logOf h p
  · simp only [prior,view,swapAt,if_pos hit]
    obtain ⟨ha,hb⟩ := bounded (evaluate h p) h (h (addr (evaluate h p)))
    obtain ⟨hc,hd⟩ := bounded (evaluate h p) (putAt h (addr (evaluate h p)) w) w
    rw [abs_le]
    constructor <;> linarith
  · have hh := fresh_replay p h _ w hit
    simp only [prior,view,swapAt,if_neg hit,hh.1,read_put,sub_self,abs_zero,le_refl]

variable [Fintype X] [Nonempty X]

theorem hidden_address (p : Query A W S) (addr : S → X → A)
    (inj : ∀ s, Function.Injective (addr s)) (q : ℕ)
    (limit : ∀ h, (logOf h p).length ≤ q) :
    avg (fun x => avg (prior p (fun s => addr s x))) ≤ q / (Fintype.card X : ℝ) := by
  rw [avg_swap (fun x h => prior p (fun s => addr s x) h)]
  rw [← avg_const (A:=A → W) ((q:ℝ) / (Fintype.card X : ℝ))]
  apply avg_mono
  intro h
  let L := logOf h p
  let B := univ.filter fun x => addr (evaluate h p) x ∈ L
  have hs : B.image (addr (evaluate h p)) ⊆ L.toFinset := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact List.mem_toFinset.mpr (mem_filter.mp hx).2
  have hb := (card_le_card hs).trans (List.toFinset_card_le _)
  rw [card_image_of_injective _ (inj _)] at hb
  unfold avg prior
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (hb.trans (limit _))

theorem hidden_program (p : Query A W S) (addr : S → X → A)
    (inj : ∀ s, Function.Injective (addr s)) (q : ℕ)
    (limit : ∀ h, (logOf h p).length ≤ q)
    (obs : X → S → (A → W) → W → ℝ)
    (bounded : ∀ x s h w, obs x s h w ∈ Set.Icc (0:ℝ) 1) :
    |avg (fun x => score p (fun s => addr s x) (obs x)) -
      avg (fun x => patched p (fun s => addr s x) (obs x))| ≤ q / (Fintype.card X : ℝ) := by
  rw [← avg_sub]
  exact (avg_abs_le _).trans ((avg_mono (fun x =>
    adaptive_program p (fun s => addr s x) (obs x) (bounded x))).trans
    (hidden_address p addr inj q limit))

lemma unit_avg {B : Type} [Fintype B] [Nonempty B] (f : B → ℝ)
    (range : ∀ b, f b ∈ Set.Icc (0:ℝ) 1) : avg f ∈ Set.Icc (0:ℝ) 1 :=
  ⟨avg_nonneg (fun b => (range b).1),
   (avg_mono (fun b => (range b).2)).trans (le_of_eq (avg_const _))⟩

lemma avg_gap {B : Type} [Fintype B] [Nonempty B] (f g : B → ℝ)
    (ε : ℝ) (h : ∀ b, |f b - g b| ≤ ε) : |avg f - avg g| ≤ ε := by
  rw [← avg_sub]
  exact (avg_abs_le _).trans ((avg_mono h).trans (le_of_eq (avg_const _)))
end PSI.Sim
