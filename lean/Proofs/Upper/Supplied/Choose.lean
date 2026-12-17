import Proofs.Upper.Supplied.Least
import Proofs.Upper.SelectAxis.Along
import Proofs.Upper.ShortLoop.Theorem

namespace VASS.Ordinary.Raw.Reward

open Bounds Chain
variable {d L M N B D E F K T : ℕ} {J : Journey d}
    {G H w u v : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {C : Chart d} {σ : ℤ}

theorem orient (he : (effect w k).natAbs = N) :
    ∃ σ : ℤ, σ.natAbs = 1 ∧ gain k σ w = (N : ℤ) := by
  rcases le_total 0 (effect w k) with hg|hg
  · exact ⟨1,rfl,by rw [gain,one_mul];omega⟩
  · exact ⟨-1,rfl,by rw [gain,neg_one_mul];omega⟩

theorem sector (hj : Served L J) (hp : π.Proper J.graph)
    (hs : π.Small K) (hsu : Supplied J π K) (hpos : 0 < π.total J.start J.finish)
    (hf : F*π.total J.start J.finish ≤ distance J)
    (h₁ : LargeAxis J π i F K) (hu : Unrelated J F) (h₀ : Unrelated J 1)
    (hij : i ≠ j) (hi : Unfunded J F i) (hj' : Unfunded J F j) :
    ∃ k σ, Sector J π i j k σ F K := by
  obtain ⟨ht,ho⟩ := two_rule _ _ _ _ _ _ hj.run hp h₁ hu hij hi hj'
  obtain ⟨_,k,C,_,hC,he,_,hz⟩ := h₁
  obtain ⟨σ,hσ,hg⟩ := orient he
  exact ⟨k,σ,hp,hs,hsu,hpos,hf,ht,ho,hσ,hg,h₀,C,hC,(hz _ (hj'.motion hj.run).le).2,
    fun _ h => (hz _ h).2⟩

theorem general (h : GapPorts 3) {P : ∀ {d}, List (Arc d) → Fin d → Fin d → ℤ → ℕ → Prop}
    {a e t : ℕ} : BranchTest P a e t := by
  obtain ⟨b,hb⟩ := h.test.general
  exact ⟨b,fun J L _ _ _ _ _ hl hd hj hg _ _ _ _ =>
    hb J L hl hd hj.length hj.updates hj.run hg.le⟩

end VASS.Ordinary.Raw.Reward
