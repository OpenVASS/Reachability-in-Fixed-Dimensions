import Proofs.Upper.MiddleList.Insert

namespace VASS.Ordinary.Raw.Terminal

open Chain Linear Linear.Ordered Linear.Grouping

variable {d L B M U X : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {F Z W : Journey d} {H K : Space d} {J : Finset (Fin d)} {i : Fin d}
  {s t : Chain d}


variable {l r P D : ℕ} {A : Middle d} {T : Track d l} {C : Spine d l r}
  {js : List (Journey d)} {bs : List (Arc d)}

open Travel

variable {I : Type} {R : I → Site d} {E s₀ h a Y : ℕ} {V W₀ : Finset (Fin d)}
  {u₀ v₀ : List (Slice d)} {c : ℕ → Row d}

namespace Track


theorem Chosen.centre (h : T.Chosen F.graph J M D C)
    (ht : T.Realizes F.graph A.first A.middle A.last H P)
    (hf : Used F L) (hg : cycleSpace F.graph ≤ H) (hj : Supported J H)
    (ha : A.Cut F V W₀ X Y U) (hp : P ≤ B) (hl : L*L ≤ B) (hm : M ≤ B) :
    ∃ c, Centre F A H J T B P D C c := by
  obtain ⟨c,hc⟩ := hf.offsets hf.updates
  have he := h.space.trans ht.space
  refine ⟨c,he,h.graph,h.entries ht,h.basis.pos,h.period ht,?_⟩
  intro I R V' W' s h₀ a E u v hb hv hu hw Z
  refine ⟨⟨hf.run,h.valid.enlarge (hm.trans hb),h.basis,hc.potential (hg.trans he.symm.le),
    fun p i => (hc.norm p i).trans ((Nat.mul_le_mul_right _ hf.length).trans (hl.trans hb)),
    hc.floor _ (fun z hz => hj z (hg hz)),h.recorded ht ha hu hw,?_⟩,
    h.original ht (hp.trans hb) hv hu hw⟩
  have h₁ : C.node 0 = A.first.pc := by rw [h.node,pcs,ht.first]
  have h₂ : C.node (Fin.last l) = A.last.pc := by rw [h.node,pcs,ht.last]
  exact ⟨hu.count,hw.count,hu.small,hw.small,h₁.symm ▸ hu.route,h₂.symm ▸ hw.route⟩

end Track

theorem scanned_panel : ScannedPanel := by
  obtain ⟨a,ha⟩ := central_paths
  have e := elementary_start (id : ℕ → ℕ)
  obtain ⟨b,hb⟩ := (e.add (e.mul e)).add ((e.add (.const 1)).elementary a)
  refine ⟨b,?_⟩
  intro d l F A T J V W H L P X Y U hd hp hl hf hg hj hc ht
  have h : L + L*L + elementary a (L+1) ≤ elementary b L := hb L
  obtain ⟨r,D,C,hC⟩ := ha _ _ _ _ _ _ (ht.data hd hp hl hf hj)
  exact ⟨r,D,C,Track.Chosen.centre hC ht hf hg hj hc (by omega) (by omega) (by omega)⟩

end VASS.Ordinary.Raw.Terminal
