import Statements.ReachLoop
import Proofs.Upper.Line.Middle

namespace VASS.Ordinary.Raw.Reward.Access

open Rounding Journey Travel
variable {d m L M N B D E F K T X H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {S : Finset (Fin d)}

def dest (x : Config d) (u w : List (Arc d)) (N : ℕ) (i : Fin d) :=
  (x.stock i : ℤ) + effect u i + (N : ℤ)*effect w i

theorem falling (hk : Keeps x y (effect w) N X) (h : 8*(effect u i).natAbs ≤ X)
    (hi : effect w i < 0) (hn : 0 < N) :
    (X : ℤ) ≤ dest x u w N i := by
  have := (hk _ hi).resolve_left hn.ne'
  unfold dest
  omega

theorem live (hk : Keeps x y (effect w) N X) (h : 8*(effect (f++g) i).natAbs ≤ X)
    (hv : BoundUpdates G K) (ha : Run G x f a) (ht : Tour G x.pc g) (hl : g.length ≤ K)
    (hx : D + K*K ≤ a.stock i) (hX : D ≤ X) :
    (D : ℤ) ≤ dest x (f++g) w N i := by
  by_cases he : effect w i < 0 ∧ 0 < N
  · exact (Int.ofNat_le.mpr hX).trans (falling hk h he.1 he.2)
  have hz : 0 ≤ (N : ℤ)*effect w i := by
    by_cases hn : N = 0
    · simp [hn]
    · exact mul_nonneg (by omega) (by omega)
  have hb := (effect_bound ht.1.subset i K (fun _ e => hv _ e i)).trans
    (Nat.mul_le_mul_right _ hl)
  have := ha.effect_eq i
  rw [dest,effect_append]
  omega

theorem quiet (hc : Walk G p w p) (hu : Walk G x.pc u x.pc) (hi : Silent G i) :
    dest x u w N i = (x.stock i : ℤ) := by
  rw [dest,hc.inactive hi,hu.inactive hi,mul_zero,add_zero,add_zero]

theorem spot (hc : Walk G p w p) (hne : w ≠ []) (ht : Tour G q g)
    (hl : g.length ≤ K) (hw : w.length ≤ K) :
    ∃ u v, g = u ++ v ∧ Line.shape G q q (K+K) u w v := by
  have he : p ∈ g.map Arc.src := by
    cases hc with
    | nil => contradiction
    | cons h => exact List.mem_map.mpr ⟨_,ht.2 h,rfl⟩
  obtain ⟨u,v,e,hu,hv⟩ := ht.1.endpoint (List.mem_append_left _ he)
  rw [e,List.length_append] at hl
  exact ⟨u,v,e,by omega,p,hu,hc,hv⟩

end VASS.Ordinary.Raw.Reward.Access
