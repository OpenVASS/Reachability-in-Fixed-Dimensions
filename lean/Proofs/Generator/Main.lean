import Proofs.Generator.Outlet
import Proofs.Generator.Certify

/-! Composition at the physical boundary and the dimension count. -/

namespace VASS.Gen

theorem physical {n D a : ℕ} (hD : 0 < D) {p : Program (Locations n)}
    (hp : Implements (coreRead n D) p.Run (supply n D a))
    {q : Program Ports} (hq : Implements poolRead q.Run (certify n)) :
    Supply (nu n+1) (F (n+4) a) (Outputs (ports n) (.seq p (q.map (ports n)))) := by
  have hc := (q.project (ports_inj n)).trans hq
  refine ⟨?_,?_⟩
  · rintro _ ⟨y,⟨x,e,g⟩,hy,rfl⟩
    have hx : Frozen (ports n) x :=
      fun j hj => ((q.frame (ports_inj n) g j hj).symm.trans (hy j hj))
    obtain ⟨hr,hd,hb⟩ := (frozen_iff hD x).mp hx
    have he := hp.sound e
    rw [core_zero] at he
    have h := supply_sound hD he hd hb (cap_read hD x)
    unfold argument at h
    rw [hr,Nat.add_zero] at h
    exact certify_sound (hc.sound g) h
  · refine ⟨output n a,by have := output_ge n a;omega,fun m => ?_⟩
    obtain ⟨C,hm,h⟩ := supply_full hD n a m
    rw [← core_zero n D] at h
    obtain ⟨x,e,he⟩ := hp.full h
    obtain ⟨hx,hx'⟩ := outlet hD x he
    have hf := certify_full n (output n a) C
    rw [← hx'] at hf
    obtain ⟨y,g,hg⟩ := hc.full (a := x) hf
    exact ⟨C,hm,y,⟨x,e,g⟩,fun j hj => (q.frame (ports_inj n) g j hj).trans (hx j hj),hg⟩

theorem supplies {n d : ℕ} (hd : 2*(n+4) ≤ d) : Supplies (n+4) d := by
  apply supply_of_prefix (r := nu n + 1) ((locations_card n).trans_le hd)
    (ports_inj n) (Nat.succ_pos _)
  intro c
  let a (w : Word) := pad (n+4) c w.length
  have ha : Arithmetic (inputs (n+4)) a := .var (.inr (.inr ⟨c,rfl⟩))
  obtain ⟨D,hD,p,hp,hp'⟩ := supply_code n ha
  obtain ⟨q,hq,hq'⟩ := certify_code (V := inputs (n+4)) n
  exact ⟨_,hp.seq (hq.map (ports n)),fun w => physical hD (hp' w) (hq' w)⟩

end VASS.Gen

namespace VASS

theorem level_four_and_above {d k : ℕ} (hk : 4 ≤ k) (hd : 2*k ≤ d) : Hard k d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm] at hd ⊢
  exact (Gen.supplies hd).hard

end VASS
