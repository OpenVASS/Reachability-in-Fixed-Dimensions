import Proofs.Upper.Spine.Visit

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Rounding Finset

variable {d l r D S P R W T Q : ℕ} {G : List (Arc d)} {J : Finset (Fin d)}
    {A : Spine d l r} {x y : Stocking d} {n : Fin l → Fin r → ℕ}
    {z : Fin (l+1) → Stocking d}

namespace Spine

variable {m : Fin l × Fin r → ℕ}

theorem Fixed.chain (hm : A.Fixed D Q T S n x y m) (hs : Scale P R W S Q T)
    (ha : A.Valid G J S) (hb : A.Basis D) (h : ∀ k, A.Paid x D Q m k)
    (k : Fin (l+1)) :
    ∃ w, Run G ⟨A.node 0,x⟩ w (A.entrance x D Q m k) ∧
      w.length ≤ k.val*(T*S^6) := by
  induction k using Fin.induction with
  | zero =>
    have he : A.entrance x D Q m 0 = ⟨A.node 0,x⟩ := by
      simp [entrance,point,start]
    rw [he]
    exact ⟨[],.nil _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨v,hv,hv'⟩ := ih
    obtain ⟨w,hw,hw'⟩ := hm.visit hs ha hb k (h k)
    refine ⟨v ++ w,hv.append hw,?_⟩
    rw [List.length_append,Fin.val_succ,Nat.succ_mul]
    exact Nat.add_le_add hv' hw'

end Spine

theorem spine_rule : SpineRule := by
  refine ⟨fun A => Spine.choose A,?_⟩
  intro d l r X Y _ G A V D P R W S T Q h v n z x y hs ha hb hc hi ht hf hx hy
  have he := Spine.ideal hc hi
  obtain ⟨m,hm⟩ := Spine.correction hs ha hb he hx hy ht
  obtain ⟨w,hw,hl⟩ := hm.chain hs ha hb (hm.paid hs ha hb he hx hf) (Fin.last l)
  have eq : A.entrance x D Q m (Fin.last l) = ⟨A.node (Fin.last l),y⟩ := by
    simp [Spine.entrance,Spine.point,hm.finish]
  rw [eq] at hw
  refine ⟨w,hw,hl.trans ?_⟩
  calc
    _ ≤ S*(T*S^6) := Nat.mul_le_mul_right _ ha.count
    _ = T*S^7 := by ring

end VASS.Ordinary.Raw.Terminal
