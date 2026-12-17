import Proofs.Upper.Literal.Split
import Proofs.Upper.Literal.Potentials
import Proofs.Upper.Literal.Size

/-! A literal description at low cost, or one test proportional to
the bit length of the port bound. The number of forbidden gap values
for this choice is one. -/

namespace VASS.Ordinary.Raw.Price

open Journey Chain
variable {d L M B D Q R K N i j m n : ℕ} {G H w u v : List (Arc d)}
    {x y z : Config d} {p : Raw.Price d} {a : Arc d} {f : Row d} {J : Journey d}

open Bounds

theorem scale_le {a c : ℕ} (hb : 2 ≤ B) (ha : a ≤ B) (hc : c ≤ B)
    (hm : m < (B+1)*a) : (m+1)*c ≤ B^4 := by
  have hl : B+1 ≤ B^2 := by
    have := Nat.mul_le_mul_right B hb
    rw [sq];omega
  rw [pow_succ B 3,pow_succ B 2]
  exact Nat.mul_le_mul ((show m+1 ≤ (B+1)*a from hm).trans (Nat.mul_le_mul hl ha)) hc

theorem log_test : LogTest := by
  obtain ⟨a,ha⟩ := literal
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((h.elementary a).add (.const 16)).add h
  refine ⟨c,?_⟩
  intro d J p L D K hd hl hv hr hp hw hk he
  let N := elementary c (L+D+K)
  have hN : elementary a (L+D+K)+16+(L+D+K) ≤ N := hc _
  have hn : 16 ≤ N := by omega
  let m := p.total J.start J.finish
  refine ⟨{m/K},by rw [Finset.card_singleton];omega,?_⟩
  intro B R hb hB hR hg
  change N ≤ B at hB
  change B^N ≤ R at hR
  rcases hg _ (Finset.mem_singleton_self _) with h₁|h₁
  · have h₂ : m < (B+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
    have h₃ := ha _ _ _ _ _ _ hd hl hv hr hp hw
    have h₄ : elementary a L ≤ B := (elementary_mono a (by omega : L ≤ L+D+K)).trans (by omega)
    have h₅ : (m+1)*elementary a L ≤ B^4 := scale_le hb (by omega) h₄ h₂
    exact Flat.small (J := J) h₃ hv hd (by omega) (by omega) (by decide : 0 < 4) h₅ hn R
  · have h₂ := Gap.power (by omega : 0 < N) hB
    have h₃ : K*R ≤ m := by rw [mul_comm];exact (Nat.le_div_iff_mul_le hk).mp h₁
    obtain ⟨A,hA⟩ := he R (by omega) h₃
    exact ⟨A,hA.enlarge (by omega : D ≤ B^N)⟩

end VASS.Ordinary.Raw.Price
