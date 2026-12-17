import Proofs.Six.Controller
import Proofs.Six.Division
import Proofs.Doubling

/-! A five-counter exponential transformation with prescribed cuts.
The coordinates are ordered p,d,s,x,t. At the end we physically restore
the order of the roles by three checked transfers. -/

namespace VASS.Six

open Action

def cancel : Action Pool :=
  (put 4 ⊗ₐ take 1 ⊗ₐ take 1 ⊗ₐ keep ⊗ₐ keep).star

def save : Action Pool :=
  (put 4 ⊗ₐ keep ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ put 1).star

def boost : Action Pool :=
  (keep ⊗ₐ keep ⊗ₐ keep ⊗ₐ put 1 ⊗ₐ keep) ;;ₐ
    ((put 4 ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ keep ⊗ₐ keep) ;;ₐ
     (keep ⊗ₐ put 1 ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ keep).star ;;ₐ
     (keep ⊗ₐ take 1 ⊗ₐ keep ⊗ₐ put 2 ⊗ₐ keep).star).star

def moveP : Action Pool := (take 1 ⊗ₐ put 1 ⊗ₐ keep ⊗ₐ keep ⊗ₐ keep).star
def moveX : Action Pool := (put 1 ⊗ₐ keep ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ keep).star
def moveT : Action Pool := (keep ⊗ₐ keep ⊗ₐ keep ⊗ₐ put 1 ⊗ₐ take 1).star

def checkPT := guard (fun a => a.1 = 0 ∧ a.2.2.2.2 = 0)
def checkD := guard (fun a => a.2.1 = 0)
def checkX := guard (fun a => a.2.2.2.1 = 0)
def checkSD := guard (fun a => a.2.2.1 = 0 ∧ a.2.1 = 0)
def checkP := guard (fun a => a.1 = 0)
def checkT := guard (fun a => a.2.2.2.2 = 0)

def rotate : Action Pool := moveP ;;ₐ checkP ;;ₐ moveX ;;ₐ checkX ;;ₐ moveT ;;ₐ checkT

def step : Action Pool :=
  rounds ;;ₐ checkPT ;;ₐ cancel ;;ₐ checkD ;;ₐ save ;;ₐ checkX ;;ₐ boost ;;ₐ checkSD ;;ₐ rotate

theorem cancel_write : Fixed cancel :=
  ((put_fixed 4).tensor (take_one.tensor (take_one.tensor (idle.tensor idle)))).star

theorem save_write : Fixed save :=
  ((put_fixed 4).tensor (idle.tensor (idle.tensor (take_one.tensor put_one)))).star

theorem boost_write : Fixed boost :=
  (idle.tensor (idle.tensor (idle.tensor (put_one.tensor idle)))).seq
    (((put_fixed 4).tensor (idle.tensor (take_one.tensor (idle.tensor idle)))).seq
      ((idle.tensor (put_one.tensor (idle.tensor (take_one.tensor idle)))).star.seq
       (idle.tensor (take_one.tensor (idle.tensor ((put_fixed 2).tensor idle)))).star)).star

theorem moveP_write : Fixed moveP :=
  (take_one.tensor (put_one.tensor (idle.tensor (idle.tensor idle)))).star

theorem moveX_write : Fixed moveX :=
  (put_one.tensor (idle.tensor (idle.tensor (take_one.tensor idle)))).star

theorem moveT_write : Fixed moveT :=
  (idle.tensor (idle.tensor (idle.tensor (put_one.tensor take_one)))).star

theorem rotate_iff (p x t : ℕ) (b : Pool) : rotate (p,0,0,x,t) b ↔ b = (x,p,0,t,0) := by
  simp only [rotate,moveP,moveX,moveT,checkP,checkX,checkT,seq,guard,star_iff,tensor_rep,
    take_rep,put_rep,keep_rep,Nat.one_mul,tensor,take,put,keep]
  constructor
  · rintro ⟨⟨a,d,s,u,v⟩,⟨i,h₁,h₂,h₃,h₄,h₅⟩,_,⟨rfl,h₆⟩,
      ⟨e,f,g,h,j⟩,⟨k,g₁,g₂,g₃,g₄,g₅⟩,_,⟨rfl,g₆⟩,
      ⟨l,m,n,o,q⟩,⟨r,l₁,l₂,l₃,l₄,l₅⟩,rfl,l₆⟩
    simp only [Prod.mk.injEq]; dsimp only at *; omega
  · rintro rfl
    refine ⟨(0,p,0,x,t),⟨p,?_⟩,_,⟨rfl,rfl⟩,(x,p,0,0,t),⟨x,?_⟩,_,⟨rfl,rfl⟩,
      _,⟨t,?_⟩,rfl,rfl⟩ <;> simp

private def body : Action Pool :=
  (put 4 ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ keep ⊗ₐ keep) ;;ₐ
  (keep ⊗ₐ put 1 ⊗ₐ keep ⊗ₐ take 1 ⊗ₐ keep).star ;;ₐ
  (keep ⊗ₐ take 1 ⊗ₐ keep ⊗ₐ put 2 ⊗ₐ keep).star

private theorem body_iff (p d s x t q e r y u : ℕ) :
    body (p,d,s,x,t) (q,e,r,y,u) ↔
      q = p+4 ∧ s = r+1 ∧ t = u ∧ twice (x,d) (y,e) := by
  simp only [body,seq,star_iff,tensor_rep,keep_rep,take_rep,put_rep,Nat.one_mul,
    tensor,put,take,keep,twice_iff]
  constructor
  · rintro ⟨⟨p₁,d₁,s₁,x₁,t₁⟩,⟨a,b,c,h,f⟩,⟨p₂,d₂,s₂,x₂,t₂⟩,
      ⟨i,hi₁,hi₂,hi₃,hi₄,hi₅⟩,j,hj₁,hj₂,hj₃,hj₄,hj₅⟩
    exact ⟨by omega,by omega,by omega,i,j,by omega,by omega,by omega,by omega⟩
  · rintro ⟨rfl,rfl,rfl,i,j,hi,hj,he,hf⟩
    exact ⟨(p+4,d,r,x,t),⟨rfl,rfl,rfl,rfl,rfl⟩,
      (p+4,d+i,r,x-i,t),⟨i,rfl,rfl,rfl,by dsimp;omega,rfl⟩,
      j,rfl,hf.symm,rfl,by dsimp;omega,rfl⟩

private theorem body_rep (n p d s x t q e r y u : ℕ) :
    body.rep n (p,d,s,x,t) (q,e,r,y,u) ↔
      q = p+4*n ∧ s = r+n ∧ t = u ∧ twice.rep n (x,d) (y,e) := by
  induction n generalizing p d s x t with
  | zero =>
    simp only [rep,Nat.mul_zero,Nat.add_zero,Prod.mk.injEq]
    omega
  | succ n ih =>
    rw [rep,rep]
    constructor
    · rintro ⟨⟨a,b,c,f,g⟩,h,k⟩
      obtain ⟨ha,hc,hg,h'⟩ := (body_iff ..).mp h
      obtain ⟨he,hc',hg',k'⟩ := (ih ..).mp k
      exact ⟨by omega,by omega,by omega,_,h',k'⟩
    · rintro ⟨hq,hs,rfl,⟨f,b⟩,h,k⟩
      exact ⟨(p+4,b,r+n,f,t),(body_iff ..).mpr ⟨rfl,hs,rfl,h⟩,
        (ih ..).mpr ⟨by omega,rfl,rfl,k⟩⟩

theorem boost_iff (p s t q e r y u : ℕ) :
    boost (p,0,s,0,t) (q,e,r,y,u) ↔
      ∃ n, q = p+4*n ∧ s = r+n ∧ t = u ∧ twice.rep n (1,0) (y,e) := by
  constructor
  · rintro ⟨⟨a,b,c,d,f⟩,⟨ha,hb,hc,hd,hf⟩,h⟩
    change body.star (a,b,c,d,f) _ at h
    obtain ⟨n,h⟩ := star_iff.mp h
    change p = a at ha
    change 0 = b at hb
    change s = c at hc
    change d = 0+1 at hd
    change t = f at hf
    subst a;subst b;subst c;subst d;subst f
    exact ⟨n,(body_rep ..).mp h⟩
  · rintro ⟨n,h⟩
    exact ⟨(p,0,s,1,t),⟨rfl,rfl,rfl,rfl,rfl⟩,star_iff.mpr ⟨n,(body_rep ..).mpr h⟩⟩

/-- After the first two cuts d must have been paid out in full. -/
theorem step_iff (p D x : ℕ) (b : Pool) :
    step (p,D,0,x,0) b ↔
      ∃ d k u v : ℕ, rounds (p,D,0,x,0) (0,d,d+k,u,0) ∧
        twice.rep k (1,0) (v,0) ∧ b = (v,4*(d+k+u),0,u,0) := by
  constructor
  · rintro ⟨⟨p₀,d,s,u,t₀⟩,hr,_,⟨rfl,hp,ht⟩,
      ⟨p₁,d₁,k,u₁,t₁⟩,hc,_,⟨rfl,hd⟩,
      ⟨p₂,d₂,s₂,x₂,t₂⟩,hs,_,⟨rfl,hx⟩,
      ⟨p₃,d₃,s₃,v,t₃⟩,hb,_,⟨rfl,hs',hd'⟩,hrot⟩
    dsimp only at hp ht hd hx hs' hd'
    subst p₀;subst t₀;subst d₁;subst x₂;subst s₃;subst d₃
    simp only [cancel,save,star_iff,tensor_rep,take_rep,put_rep,keep_rep,Nat.one_mul,
      tensor,take,put,keep] at hc hs
    obtain ⟨a,ha,ha',h₁,h₂,h₃⟩ := hc
    obtain ⟨j,hj,hj',g₁,g₂,g₃⟩ := hs
    subst d₂
    obtain ⟨n,hn,hn',hn'',e⟩ := (boost_iff ..).mp hb
    rw [rotate_iff] at hrot
    have H : s = d+n := by omega
    rw [H] at hr
    refine ⟨d,n,u,v,hr,e,hrot.trans ?_⟩
    have h₄ : p₃ = 4*(d+n+u) := by omega
    have h₅ : t₃ = u := by omega
    rw [h₄,h₅]
  · rintro ⟨d,k,u,v,hr,hb,rfl⟩
    refine ⟨_,hr,_,⟨rfl,rfl,rfl⟩,(4*d,0,k,u,0),?_,_,⟨rfl,rfl⟩,
      (4*d+4*u,0,k,0,u),?_,_,⟨rfl,rfl⟩,(4*(d+k+u),0,0,v,u),
      (boost_iff ..).mpr ⟨k,by omega,by omega,rfl,hb⟩,_,⟨rfl,rfl,rfl⟩,(rotate_iff ..).mpr rfl⟩
    · rw [cancel,star_iff]
      exact ⟨d,by simp [tensor_rep,take_rep,put_rep,keep_rep,tensor,take,put,keep,Nat.add_comm]⟩
    · rw [save,star_iff]
      exact ⟨u,by simp [tensor_rep,take_rep,put_rep,keep_rep,tensor,take,put,keep]⟩

end VASS.Six
