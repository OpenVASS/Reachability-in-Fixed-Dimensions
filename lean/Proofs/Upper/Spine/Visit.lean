import Proofs.Upper.Spine.Padding
import Proofs.Upper.Return.Actual

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Spine

variable {m : Fin l × Fin r → ℕ}

def point (p : ℕ) (b : Row d) : Config d := ⟨p,fun i => (b i).toNat⟩

def entrance (A : Spine d l r) (x : Stocking d) (D Q : ℕ) (m : Fin l × Fin r → ℕ)
    (k : Fin (l+1)) := point (A.node k) (A.cut x D Q m k)

def leave (A : Spine d l r) (x : Stocking d) (D Q : ℕ) (m : Fin l × Fin r → ℕ)
    (k : Fin l) (i : Fin d) := A.cut x D Q m k.succ i - effect (A.path k) i

structure Paid (A : Spine d l r) (x : Stocking d) (D Q : ℕ) (m : Fin l × Fin r → ℕ)
    (k : Fin l) : Prop where
  nonneg : ∀ i, 0 ≤ A.cut x D Q m k.castSucc i
  guards : ∀ i, Floor (A.graph k) (A.entrance x D Q m k.castSucc) i ∨
    ((Q : ℤ) ≤ A.cut x D Q m k.castSucc i ∧ (Q : ℤ) ≤ A.leave x D Q m k i)
  path : Legal univ (A.leave x D Q m k) (A.path k)

theorem Fixed.paid (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (hi : A.Ideal J D T S n z)
    (hx : Near T S Q x (z 0)) (hf : A.Safe J x) (k : Fin l) :
    A.Paid x D Q m k := by
  have margin := hm.margin hs ha hb hi hx
  have hq (i) (hj : i ∈ J) : (Q : ℤ) ≤ A.leave x D Q m k i := by
    have := margin k.succ i hj
    have := ha.path_le k i
    unfold leave
    omega
  have hl : Legal J (A.leave x D Q m k) (A.path k) := by
    apply Legal.by_length (ha.paths k).subset ha.updates
    intro i hj
    apply le_trans _ (hq i hj)
    exact_mod_cast (Nat.mul_le_mul_left S (ha.short k).2.1).trans
      ((sq S).ge.trans (hs.q_large (show 2 ≤ 128 by decide)))
  refine ⟨fun i => ?_,fun i => ?_,fun u v e i _ => ?_⟩
  · by_cases hj : i ∈ J
    · have := margin k.castSucc i hj
      omega
    · exact (inactive ha hf hj D Q m k).2.2.start _ (mem_singleton_self _)
  · by_cases hj : i ∈ J
    · have := margin k.castSucc i hj
      exact .inr ⟨by omega,hq _ hj⟩
    · left
      intro q w hw
      have he := inactive ha hf hj D Q m k
      have hp := he.2.2.start _ (mem_singleton_self _)
      change 0 ≤ (↑(A.cut x D Q m k.castSucc i).toNat : ℤ) + _
      rw [Int.toNat_of_nonneg hp]
      exact he.2.1 q w hw
  · by_cases hj : i ∈ J
    · exact hl _ _ e _ hj
    · have he := inactive ha hf hj D Q m k
      rw [leave,he.1]
      exact he.2.2 _ _ e _ (mem_singleton_self _)

theorem path_run {p q : ℕ} {w : List (Arc d)} {b : Row d}
    (hw : Walk G p w q) (hl : Legal univ b w) :
    Run G (point p b) w (point q (b+effect w)) := by
  have he : Travel.stocks (point p b) = b :=
    funext fun i => Int.toNat_of_nonneg (hl.start i (mem_univ _))
  obtain ⟨c,hc,hq⟩ := Travel.execute hw (z := point p b) rfl (by rw [he];exact hl)
  have es : c.stock = (point q (b+effect w)).stock := by
    funext i
    have ht := hc.effect_eq i
    change (c.stock i : ℤ) = Travel.stocks (point p b) i + _ at ht
    rw [he] at ht
    change _ = (b i + effect w i).toNat
    rw [← ht,Int.toNat_natCast]
  have hh : c = point q (b+effect w) := by
    rw [← hq]
    exact congrArg (Config.mk c.pc) es
  exact hh ▸ hc

theorem Fixed.visit (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (k : Fin l) (hf : A.Paid x D Q m k) :
    ∃ w, Run G (A.entrance x D Q m k.castSucc) w (A.entrance x D Q m k.succ) ∧
      w.length ≤ T*S^6 := by
  let b := A.leave x D Q m k
  let a := A.entrance x D Q m k.castSucc
  let c := point (A.node k.castSucc) b
  have ea (i) : (a.stock i : ℤ) = A.cut x D Q m k.castSucc i :=
    Int.toNat_of_nonneg (hf.nonneg i)
  have ec (i) : (c.stock i : ℤ) = A.leave x D Q m k i :=
    Int.toNat_of_nonneg (hf.path.start _ (mem_univ i))
  have he (i) : (c.stock i : ℤ) = a.stock i + (↑(D*Q) : ℤ)*effect (A.tour k) i +
      volume (A.activeCycles k) (A.activeCounts m k) i + effect [] i := by
    rw [ec,ea,leave,step,extra,volume_eq,effect_nil]
    ring
  have hg (i) : Floor (A.graph k) a i ∨ Rounding.reserve S (D*Q) (A.tour k) []
      (A.activeCycles k) (A.activeCounts m k) ≤ min (a.stock i) (c.stock i) := by
    rcases hf.guards i with hh|⟨hu,hv⟩
    · exact .inl hh
    · right
      rw [← ea] at hu
      rw [← ec] at hv
      exact (hm.reserve hs ha hb k).trans (le_min (by omega) (by omega))
  obtain ⟨w,hw,hlen⟩ := guarded_visit (A.graph k) a c (A.tour k) [] (A.activeCycles k)
    (A.activeCounts m k) (D*Q) S (Nat.mul_pos hb.pos hs.qpos) (ha.tours k)
    (.nil _) (simple ha k) (fun e h => ha.updates e (ha.sub k h)) he hg
  have hr := path_run (ha.paths k) hf.path
  have eq : A.leave x D Q m k + effect (A.path k) = A.cut x D Q m k.succ :=
    funext fun _ => sub_add_cancel ..
  rw [eq] at hr
  refine ⟨w ++ A.path k,((hw.mono (ha.sub k)).append hr),?_⟩
  rw [List.length_append,hlen,List.length_nil,Nat.add_zero]
  exact hm.cost hs ha hb k

end Spine
end VASS.Ordinary.Raw.Terminal
