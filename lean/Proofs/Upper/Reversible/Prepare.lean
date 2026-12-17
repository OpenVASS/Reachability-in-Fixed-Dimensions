import Proofs.Upper.Reversible.Schedule

namespace VASS.Ordinary.Raw.Reversible

open Rounding Journey

variable {d p q b t L B k N M D R : ℕ} {I : Type} [Fintype I]
    {C : I → List (Arc d)} {G H W T w u v : List (Arc d)}
    {x y z : Config d} {n m r : I → ℕ} {S : Finset (Fin d)}
    {J K : Journey d} {A E : End d} {P : Sheet d}

open Linear Bounds

theorem schedule :
    ∃ a, ∀ {d : ℕ} (J : Journey d) (L : ℕ),
      d ≤ L → J.graph.length ≤ L → BoundUpdates J.graph L →
      J.instanceOf.stronglyConnected → Run J.graph J.start J.word J.finish → Paid J →
      let k := elementary a L
      ∀ b, k ≤ b → ShallowAt J ((markFactor b+1)*k) ∨
        ∃ s : Schedule J k b, marginSize d s.count (L*L) ≤ k ∧
          ∃ n, Balance s.cycles s.path J.start J.finish n := by
  classical
  obtain ⟨a,ha⟩ := preparation
  obtain ⟨r,hr⟩ := rates
  have h := elementary_start (id : ℕ → ℕ)
  obtain ⟨c,hc⟩ := ((h.elementary r).add (h.elementary a)).add
    (h.mul (((Within.const 2).mul h).add (.const 1)))
  refine ⟨c,?_⟩
  intro d J L hd hl hv hs hw hf k b hb
  have hL : L ≤ k := (Nat.le_add_right ..).trans (elementary_ge c L)
  have h₀ : elementary r L + elementary a L + L*(2*L+1) ≤ k := hc L
  let S := Finset.univ.filter fun i => ¬Silent J.graph i
  have hi (i) (h : i ∉ S) : Silent J.graph i :=
    Classical.byContradiction fun e => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have hx (i) (h : i ∉ S) := (hf i (hi i h)).1
  have hy (i) (h : i ∉ S) := (hf i (hi i h)).2
  rcases ha _ _ _ _ S L (markFactor b) hd hl hv hs hw hx hy with
    ⟨i,hi',hlim⟩ | ⟨h₁,h₂⟩
  · have ha := (Finset.mem_filter.mp hi').2
    unfold Silent at ha
    push Not at ha
    exact .inl ⟨i,ha,fun u v z e h => (hlim u v z e h).trans
      (Nat.mul_le_mul_left _ (by omega))⟩
  obtain ⟨m,C,hC,hm⟩ := list_cycles J.graph hl
  obtain ⟨W,n,hW,hw',he,_⟩ := hC.decompose hw
  have h₃ := (hr _ _ _ hd hm).trans (by omega : elementary r L ≤ k)
  unfold rate at h₃
  have h₄ := hC.size hl
  rw [Fintype.card_fin] at h₄
  obtain ⟨U,hU,hu⟩ := short_tour hs hl
  have hb' : elementary a L ≤ b := by omega
  obtain ⟨A,hA,hx,hm⟩ := h₁.mono hb'
  obtain ⟨E,hE,hy,hg⟩ := h₂.mono hb'
  let s : Schedule J k b :=
    ⟨m,C,U,W,S,A,E,hb,hl.trans hL,fun _ h _ => (hv _ h _).trans hL,hC,by omega,
      by omega,hU,by omega,hW,(hw'.trans hl).trans hL,hi,hA,hE,hx,hy,hm,hg⟩
  exact .inr ⟨s,show marginSize d m (L*L) ≤ k by omega,n,he⟩

end VASS.Ordinary.Raw.Reversible
