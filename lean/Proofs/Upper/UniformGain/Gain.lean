import Proofs.Upper.UniformGain.Sum

namespace VASS.Ordinary.Travel
open Linear

variable {d p q L V M E k N B : ℕ} {G w u v b : List (Arc d)} {S C U : Finset (Fin d)}
    {a : Loop d} {l : List (Loop d)}
variable {bs : List (List (Arc d))}

theorem strict_pieces (hp : positiveSum Loop.gain U l)
    (he : (l.map Loop.word).flatten.Perm bs.flatten) :
    positiveSum effect U bs := by
  intro i hi
  rw [← effect_flatten,← effect_perm he,gain_sum]
  exact hp i hi

theorem uniform_gain : UniformGain := by
  intro d G S C U L V l hl hv hsc hr hp
  obtain ⟨s,hs,hg,hc⟩ := fewer hp
  obtain ⟨M,hm,hgap⟩ := threshold hc L V
  let E := accuracy d L V M
  obtain ⟨bs,he,hb⟩ := partition_all s fun a ha =>
    available (E := E) hl hv hsc (hr a (hs ha)) (hs ha) (hgap a ha)
  obtain ⟨b,hh,hi,_,hn⟩ := sparse_list effect U bs (pieceSize d L V M * V)
    (strict_pieces hg he) (fun b h i _ => (hb b h).size i)
  have hn' : b.length ≤ amount d L V M :=
    hn.trans (count_mono (by simpa using Finset.card_le_univ U) _)
  obtain ⟨v,ha,ht,hv⟩ := combine b (fun a h => hb a (hh h))
  have hE : b.length * V < E := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hn')
  refine ⟨v,ha,?_,ht.trans ((Nat.mul_le_mul_right _ hn').trans hm)⟩
  intro i hu
  rw [← gain_sum]
  exact hv.strict (multiplier_pos ..) hE i (by rw [effect_flatten];exact hi i hu)

end VASS.Ordinary.Travel
