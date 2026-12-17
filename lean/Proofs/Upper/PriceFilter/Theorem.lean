import Proofs.Upper.PriceFilter.Pairing
import Proofs.Upper.PriceFilter.Charges

namespace VASS.Linear.Timeline

open Matrix

variable {I J K D : Type} {n h t : ℕ}
    [Fintype I] [Fintype J] [Fintype K] [Fintype D]
    {P : Job n I J} {v : K → Step n I J} {x : K → ℝ} {w : D → Step n I J}
    {m : Fin (n+1) → I → ℝ} {a : J → ℝ} {r η : ℝ} {i : I} {j : J}
    {B δ : ℝ} {q : Quote I J} {z : Step n I J}

theorem price_filter : PriceFilter := by
  intro n I J _ _ P B δ hb hδ he hy hz hsol
  have hb' := zero_le_one.trans hb
  obtain ⟨K,fi,v,x,hp,ht⟩ := timed_prices P (δ^2) (fun z h => (hz z h).1) hsol (sq_pos_of_pos hδ)
  refine ⟨K,fi,v,x,hp,?_⟩
  intro D _ w hw
  obtain ⟨m,a,hc,hj,_,_,hg,hr⟩ := ht w hw
  have hv (k) := hz _ (hp.legal k)
  refine ⟨adjusted m a B δ hb' hδ,
    fun k => profit_le hc.cuts hc.fees hb' hδ he (hv k) (hc.control k),
    fun j => profit_le hc.cuts hc.fees hb' hδ he (hz _ (hw j)) (hj j),
    jump_charge hp hc.cuts hb' hδ hg,exit_charge hp hc.cuts hb' hδ hg hy,fun h => ?_⟩
  have hu := revenue_change hc.cuts hc.fees hb' hδ he hv hp.nonneg h
  linarith only [hu,mul_le_mul_of_nonneg_left (hr h) hb']

end VASS.Linear.Timeline
