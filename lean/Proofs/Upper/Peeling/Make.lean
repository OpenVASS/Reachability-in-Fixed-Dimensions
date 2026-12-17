import Proofs.Upper.Peeling.Add

namespace VASS.Ordinary.Raw.Reward.Layers.Peel

open Finset
variable {n k j p q T L M N X Y x y : ℕ} {d g : ℕ → ℤ}
    {m r z : ℕ → ℕ} {h : Trace} {P Q : Packet} {S : Key → Packet} {F : Frame} {v : Key → ℕ}

def make (x y p q : ℕ) (r : ℕ → ℕ) (P : Packet) (S : Key → Packet) : Frame :=
  ⟨x+p*P.1,y+q*P.2.1,r+P.2.2,S⟩

theorem small (hx : x+y ≤ M) (hr : ∀ k < n, r k ≤ M) (hp : Limited n N P)
    (p q : ℕ) (S : Key → Packet) :
    (make x y p q r P S).Small n (M+(p+q+1)*N) := by
  obtain ⟨h₁,h₂⟩ := hp
  unfold load at h₁
  have := Nat.mul_le_mul_left p (show P.1 ≤ N by omega)
  have := Nat.mul_le_mul_left q (show P.2.1 ≤ N by omega)
  simp only [Frame.Small,make,Pi.add_apply,add_mul,one_mul]
  exact ⟨by omega,fun k hk => by have := hr k hk;have := h₂ k hk;omega⟩

theorem supports (h : Protects n T p q X Y d m x y r) (hp : Inside n d P)
    (hs : ∀ t, Admissible n d g L (S t)) :
    (make x y p q r P S).Backs n T p q X Y d m := by
  intro v
  exact (h.add hp).add ((make x y p q r P S).inside (fun i => (hs i).1) v)

theorem value_eq (hm : ∀ k < n, m k = r k + Q.2.2 k) (g : ℕ → ℤ) :
    score g m n = score g r n + score g Q.2.2 n := by
  rw [← score_add]
  exact score_eq le_rfl hm

theorem holds (hp : 0 < p) (hq : 0 < q)
    (hx : X = x+p*Q.1) (hy : Y = y+q*Q.2.1)
    (hm : ∀ k < n, m k = r k + Q.2.2 k)
    (hv : ∑ i, v i ≤ load Q) (hd : Coincide n d (P+mix S v) Q)
    (hg : score g (P+mix S v).2.2 n = score g Q.2.2 n) :
    (make x y p q r P S).Holds n p q X Y d g m v := by
  obtain ⟨h₁,h₂,h₃⟩ := hd
  rw [Prod.fst_add] at h₁
  rw [Prod.snd_add,Prod.fst_add] at h₂
  rw [Prod.snd_add,Prod.snd_add,score_add] at h₃ hg
  simp only [Frame.Holds,Frame.start,Frame.other,Frame.counts,Frame.packet,make]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [add_assoc,← mul_add];exact (congrArg (fun a => x+p*a) h₁).trans hx.symm
  · rw [add_assoc,← mul_add];exact (congrArg (fun a => y+q*a) h₂).trans hy.symm
  · rw [score_add,score_add,value_eq hm,add_assoc];exact congrArg _ h₃
  · rw [score_add,score_add,value_eq hm,add_assoc];exact congrArg _ hg
  · unfold load at hv
    have := Nat.le_mul_of_pos_left Q.1 hp
    have := Nat.le_mul_of_pos_left Q.2.1 hq
    omega

end VASS.Ordinary.Raw.Reward.Layers.Peel
