import Mathlib
/-! Pointwise identities for the wire operations of ScalePSI v32. -/
namespace PSI
variable {F : Type} [Field F] [CharP F 2]

lemma cancelPair (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x
lemma xorSub (x y : F) : x - y = x + y := CharTwo.sub_eq_add x y

-- W_P private wire, with the canonical public correction.
def verifyTag (m k r : F) := m + k * r

lemma offset_tag (k m r x : F) :
    verifyTag m k r + k * (x+r) = verifyTag m k x := by
  unfold verifyTag
  rw [mul_add,show m+k*r+(k*x+k*r)=m+k*x+(k*r+k*r) by ring,cancelPair,add_zero]

def bindBijection (c x : F) : (F × F) ≃ (F × F) where
  toFun p := (verifyTag p.2 c p.1,x+p.1)
  invFun w := (w.2-x,w.1-c*(w.2-x))
  left_inv := by
    rintro ⟨r,m⟩
    dsimp [verifyTag]
    simp [add_comm]
  right_inv := by
    rintro ⟨k,d⟩
    dsimp [verifyTag]
    simp [add_comm]

lemma oldToShared (m x c k : F) :
    (m+c*x) + verifyTag m k x = (c+k)*x := by
  unfold verifyTag
  rw [add_add_add_comm, cancelPair, zero_add, add_mul]

lemma raw_A (a b r m u k t s : F) :
    s + ((t + u*(m+k*r)) + u*(a+r)*k) + a*(b+u*k) =
    s + t + u*m + a*b := by
  rw [show s + ((t + u*(m+k*r)) + u*(a+r)*k) + a*(b+u*k) =
    s+t+u*m+a*b + ((u*k*(a+r))+(u*k*(a+r))) by ring,cancelPair,add_zero]

lemma raw_B (a b r k0 u k kh s t : F) :
    (s+u*(k0+k*r)) + (t+u*(a+r)*kh) + a*(b+u*kh) =
    (s+a*b)+t+u*k0+u*(k+kh)*r := by
  rw [show (s+u*(k0+k*r)) + (t+u*(a+r)*kh) + a*(b+u*kh) =
    (s+a*b)+t+u*k0+u*(k+kh)*r + ((a*u*kh)+(a*u*kh)) by ring,cancelPair,add_zero]

omit [CharP F 2] in
lemma affine_injective (c m : F) (h : m ≠ 0) :
    Function.Injective (fun k : F => c + k*m) := by
  intro a b hab
  exact mul_right_cancel₀ h (add_left_cancel hab)

lemma wrong_key_guard (t u k kh : F) (hu : u ≠ 0) (h : k ≠ kh) :
    Function.Injective (fun r : F => t+u*(k+kh)*r) := by
  intro a b hab
  apply mul_left_cancel₀ (mul_ne_zero hu (show k+kh ≠ 0 by
    rw [← xorSub]; exact sub_ne_zero.mpr h))
  exact add_left_cancel hab

omit [CharP F 2] in
lemma aux_A (s t a b v n u m β r e : F) :
    s + ((t+v*n)+u*((m+β*r)+β*e)) + a*(b+u*β) =
    (s+t+v*n+u*m+a*b) + (u*(a+r+e))*β := by ring

omit [CharP F 2] in
lemma aux_B (s t a v α n r d u k β e y : F) :
    (s + v*((n+α*r)+α*d) + u*(k+β*(a+v*α+e))) + t + (a+v*α)*y =
    (s+t+v*n+u*(k+β*e)+a*(u*β+y)) + (v*(r+d+u*β+y))*α := by ring

lemma blinded_column (a b v u α β n m s t : F) (h : s+t=a*b) :
    (s + v*(n+α*b) + u*m) + (t+v*n+u*(m+β*(a+v*α))) = (a+v*α)*(b+u*β) := by
  rw [show (s + v*(n+α*b) + u*m) + (t+v*n+u*(m+β*(a+v*α))) =
      (s+t)+v*α*b+u*β*(a+v*α)+((v*n+u*m)+(v*n+u*m)) by ring,
      h,cancelPair,add_zero]
  ring

lemma multiply_cross (x y a b : F) :
    a*b+(x+a)*b+(y+b)*a+(x+a)*(y+b)=x*y := by
  rw [show a*b+(x+a)*b+(y+b)*a+(x+a)*(y+b)=
      x*y+((a*b+a*b+x*b+y*a)+(a*b+a*b+x*b+y*a)) by ring,
      cancelPair,add_zero]

lemma residual (v z c k l r : F) (auth : l+r=(c+k)*v) :
    r+k*z = (l+c*z)+(c+k)*(v+z) := by
  rw [mul_add,← auth,show (l+c*z)+(l+r+(c+k)*z)=
    r+k*z+((l+c*z)+(l+c*z)) by ring,cancelPair,add_zero]

lemma wrong_opening (v z c l : F) (h : v ≠ z) :
    Function.Injective (fun k : F => (l+c*z)+(c+k)*(v+z)) := by
  intro x y he
  have hn : v+z ≠ 0 := by rw [← xorSub]; exact sub_ne_zero.mpr h
  exact add_left_cancel (mul_right_cancel₀ hn (add_left_cancel he))

lemma coefficient_cancel (p x b : F) : x*b+(p+b)*x=p*x := by
  rw [add_mul,mul_comm b x,add_left_comm,cancelPair,add_zero]

omit [CharP F 2] in
lemma protected_power (x r : F) (h : r ≠ 0) (j : ℕ) :
    (x/r)^j*r^j=x^j := by rw [← mul_pow,div_mul_cancel₀ x h]

lemma final_product (x q b f : F) : q*b+(x+q)*b+(q+(x+q))*(f+b)=x*f := by
  rw [add_left_comm q x q,cancelPair,add_zero,add_mul,mul_add,
    show q*b+(x*b+q*b)+(x*f+x*b)=x*f+((q*b+x*b)+(q*b+x*b)) by ring,
    cancelPair,add_zero]

lemma refreshed (a h l t z u γ c k : F) (hv : a+h=z) (hm : l+t=(c+k)*z) :
    a+(u+a)=u ∧ l+(γ+l)=γ ∧ h+(u+a)=z+u ∧ t+(γ+l)=(c+k)*z+γ := by
  rw [add_left_comm a u a,cancelPair,add_zero,add_left_comm l γ l,cancelPair,add_zero,
      ← hm,← hv]
  exact ⟨rfl,rfl,by ring,by ring⟩

end PSI
