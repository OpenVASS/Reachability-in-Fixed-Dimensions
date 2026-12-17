import Proofs.Upper.Annihilator.Scanned

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Finset

noncomputable section

variable {d l r D L B M S P R W Q T c p q : ℕ} {G : List (Arc d)} {J U : Finset (Fin d)}
  {A : Spine d l r} {x y u v : Stocking d} {f : ℕ → Row d} {E F : End d}

namespace Panel

variable {I : Panel d l r} {Z : Fin d → Row d}

theorem build : Build := by
  obtain ⟨c,hc⟩ := scan_tickets
  refine ⟨c,?_⟩
  intro d l r I P R M W S Q T sc hw hm hi
  have hs := budget hm sc
  obtain ⟨Z,hz⟩ := annihilator I.stem I.old.graph I.active I.potential I.period
    (2^M) (2^M) hi.valid hi.levels hi.norm
  cases he : I.ends with
  | fixed L B E F => exact ⟨_,Z,hi.built_fixed he hz hs sc⟩
  | scanned U V s t =>
    have ha := hi.sides
    rw [he,Sides.Ready] at ha
    obtain ⟨hℓ,hℓ',_,_,hl,hr⟩ := ha
    have hk : ticketSize M ≤ S := (in_room.trans hm).trans (Nat.lt_two_pow_self.le.trans sc.data)
    have hW := hw.trans (Nat.pow_le_pow_right (by decide) (Slice.within M))
    have hd := hi.basis.pos
    have hu := hi.basis.le hi.valid
    obtain ⟨u,Lft,hL⟩ := hc _ _ _ _ M P R W W S Q T _ _ _ _ _ sc hz.forward hz.support hi.dim
      hd hu le_rfl hW hℓ hk hl
    obtain ⟨v,Rgt,hR⟩ := hc _ _ _ _ M P R W W S Q T _ _ _ _ _ sc hz.backward hz.support hi.dim
      hd hu le_rfl hW hℓ' hk hr
    exact ⟨pair Lft Rgt,Z,hi.built_scanned he hz hs sc ⟨u,hL⟩ ⟨v,hR⟩⟩

end Panel
end
end VASS.Ordinary.Raw.Terminal
