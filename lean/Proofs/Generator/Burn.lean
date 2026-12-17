import Proofs.Generator.HigherStep
import Proofs.Generator.SecondStep
import Proofs.Generator.ExpStep

/-!
Digit updates indexed from zero. The head of the stored list is x₂.
A burn follows a decrement. It sees the new suffix and fills the
immediately preceding digit. Decrements of the top digit happen in
finite control, with the same burn code.
-/

namespace VASS.Gen

open Action

def boost : ℕ → Digits → Digits
  | _, [] => []
  | 0, x::l => (x+1)::l
  | j+1, x::l => x :: boost j l

theorem boost_append (a l : Digits) :
    boost a.length (a ++ l) = a ++ boost 0 l := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.length_cons,List.cons_append,boost,ih];rfl

theorem boost_after (a l : Digits) (i : ℕ) :
    boost (a.length+1) (a ++ i::l) = a ++ i::boost 0 l := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.length_cons,List.cons_append,boost,ih];rfl

def Form (n t : ℕ) (u : Core) :=
  u.2.1.length = n ∧ Valid (u.2.1 ++ [t]) u.1.1 (argument u.1) u.2.2

def Before (n t j : ℕ) (u : Core) :=
  u.2.1.length = n ∧ Valid (boost j (u.2.1 ++ [t])) u.1.1 (argument u.1) u.2.2

def burn (κ n : ℕ) : ℕ → Cmd
  | 0 => localize (Second.op n)
  | j+1 => beneath j (Higher.increasePrev κ j)

theorem burn_code (κ : ℕ) {n j : ℕ} (hj : j ≤ n) : CCode n (burn κ n j) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  cases j with
  | zero => exact Second.op_code _ _
  | succ j =>
    rw [show j + 1 + m = j + (m+1) by omega]
    exact (Higher.increasePrev_code κ j m).beneath _

theorem split_top (d : Digits) (t : ℕ) : ∃ x l, d ++ [t] = x::l := by
  cases d <;> exact ⟨_,_,rfl⟩

theorem burn_sound {n t κ j : ℕ} (hk : 8*(n+3) ≤ κ) (hj : j ≤ n)
    {u v : Core} (h : burn κ n j t u v) (ha : Before n t j u) : Form n t v := by
  cases j with
  | zero =>
    obtain ⟨he,h⟩ := h
    obtain ⟨hn,ha⟩ := ha
    refine ⟨he ▸ hn,?_⟩
    change Valid (v.2.1 ++ [t]) _ _ _
    rw [← he]
    obtain ⟨x,l,e⟩ := split_top u.2.1 t
    rw [e] at h ha ⊢
    have hl := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil,hn] at hl
    exact Second.op_sound (by omega) h ha
  | succ j =>
    obtain ⟨a,⟨r,d,b⟩,⟨s,f,g⟩,hl,rfl,rfl,i,k,w,p,he,hf,h',m,hk',hh,h₁,h₂⟩ := h
    change d = i::w at he
    change f = k::w at hf
    subst d f
    change k = i+κ+m at hk'
    subst k
    change p.1 = s.1 at hh
    change p.2.1 = s.2.1 at h₁
    change p.2.2 = s.2.2+m at h₂
    change Higher.op κ j (w ++ [t]) (r,b) (p,g) at h'
    obtain ⟨x,l,e⟩ := split_top w t
    rw [e] at h'
    let c : Higher.Context := ⟨j,κ,argument r,x,l,by omega⟩
    obtain ⟨hn,ha⟩ := ha
    simp only [prepend,List.append_assoc,List.cons_append] at hn ha
    rw [← hl,boost_after,e,boost] at ha
    obtain ⟨hr,hp,hg,hs,hle⟩ := c.op_sound h' rfl ha.1
    have hz : argument s + m = c.z := by unfold argument at hp ⊢;omega
    refine ⟨?_,?_⟩
    · simpa only [prepend,List.length_append,List.length_cons] using hn
    · simp only [prepend,List.append_assoc,List.cons_append,e]
      rw [← hh,← hr]
      exact c.preserve hl hz hs hg hle ha

/-- A stack of q unprocessed units at level j+1, all lower
digits zero, followed by an untouched suffix. -/
def stack (j q : ℕ) (d : Digits) (z : ℕ) (a : Bank) : Core :=
  match j with
  | 0 => ((q,z,0),d,a)
  | j+1 => ((0,z,0),blank j ++ q::d,a)

def Exact (t : ℕ) (x : Core) :=
  Tight (x.2.1 ++ [t]) x.1.1 (argument x.1) x.2.2

theorem stack_zero (j : ℕ) (d : Digits) (z : ℕ) (a : Bank) :
    stack j 0 d z a = ((0,z,0),blank j ++ d,a) := by
  cases j with
  | zero => rfl
  | succ j => rw [stack,blank_snoc,List.append_assoc,List.singleton_append]

theorem burn_full {n t κ j z : ℕ} (hk : 8*(n+3) ≤ κ) (hj : j ≤ n)
    {d : Digits} (hd : j+d.length = n) {a : Bank}
    (ha : Tight (blank j ++ boost 0 (d ++ [t])) 0 z a) :
    ∃ b : Bank, Path (burn κ n j t) ((0,z,0),blank j ++ d,a)
      (stack j (z+offset κ j) d 0 b) ∧ Exact t (stack j (z+offset κ j) d 0 b) := by
  obtain ⟨x,l,e⟩ := split_top d t
  rw [e,boost] at ha
  cases j with
  | zero =>
    have hl := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    obtain ⟨b,hb,hb',_⟩ := Second.op_full (N := n) (x := x) (l := l) (by omega) ha
    refine ⟨b,Path.localize (P := Second.op n) ?_,?_⟩
    · rw [blank_nil,List.nil_append,e];exact hb
    · simp only [Exact,stack,argument,offset,if_true,e]
      exact hb'
  | succ j =>
    let c : Higher.Context := ⟨j,κ,z,x,l,by omega⟩
    obtain ⟨b,hb,hb'⟩ := c.op_full ha
    rw [blank_snoc,List.append_assoc,List.singleton_append]
    simp only [offset,Nat.succ_ne_zero,if_false,stack]
    refine ⟨b,?_,?_⟩
    · apply Multiples.mono hb
      intro k _ h
      refine ⟨blank j,((0,z,0),0::d,Dilation k a),((0,0,0),(z+κ)::d,Dilation k b),
        blank_length j,rfl,rfl,0,z+κ,d,(0,0,z),rfl,rfl,?_,z,by dsimp;omega,rfl,rfl,
        (Nat.zero_add _).symm⟩
      rw [e];exact h
    · simp only [Exact,argument,List.append_assoc,List.cons_append,e]
      exact hb'

end VASS.Gen
