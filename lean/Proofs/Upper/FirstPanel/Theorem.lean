import Proofs.Upper.FirstPanel.Inputs

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d n b s L M B D X : ℕ} {G w u v T : List (Arc d)} {x y : Config d}
  {J U V : Finset (Fin d)} {F : Journey d} {C : Fin n → List (Arc d)}
  {A : Spine d 1 n} {c : ℕ → Row d}


theorem First.budget (a b : ℕ) : ∃ c, ∀ L,
    let M := elementary a (L+1)
    L + M + L*L + elementary b (L+M) ≤ elementary c L := by
  have h := elementary_start (id : ℕ → ℕ)
  have hm := (h.add (.const 1)).elementary a
  exact ((h.add hm).add (h.mul h)).add ((h.add hm).elementary b)

theorem first_panel : FirstPanel := by
  obtain ⟨a,ha⟩ := central_paths
  obtain ⟨b,hb⟩ := fixed_setup
  obtain ⟨c,hc⟩ := First.budget a b
  refine ⟨c,?_⟩
  intro d F J L hd hf hj hz B
  let M := elementary a (L+1)
  have hmax : L + M + L*L + elementary b (L+M) ≤ B := hc L
  have hsize : elementary b (L+M) ≤ B := by omega
  obtain ⟨n,D,A,hA⟩ := ha _ _ _ _ _ _ (First.data hd hf hj)
  have hD : D ≤ M := hA.basis.le hA.valid
  have hr := hf
  obtain ⟨hl,hv,hs,hw,_⟩ := hr
  rcases hb F.graph J F.start F.finish F.word (L+M) D (by omega) (by omega)
    (fun e he i => (hv e he i).trans (Nat.le_add_right ..)) hA.basis.pos
    (by omega) hs hw with ⟨i,hi,hi'⟩|⟨⟨u,hu⟩,⟨v,hv⟩⟩
  · exact .inl ⟨i,hi,fun _ _ _ he h => (hi' _ _ _ he h).trans hsize⟩
  right
  intro U V X hU hV hx hy
  exact First.offer hA hf hj (by omega) (by omega) hsize (by omega) hz hu hv hU hV hx hy

end VASS.Ordinary.Raw.Terminal
