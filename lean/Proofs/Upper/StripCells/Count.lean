import Proofs.Upper.StripCells.Passage
import Proofs.Upper.SupportedMixed.Names

/-! Key each bridge by its source in the old graph and a small
reading or exchange residue. No dependence on the stored threshold
appears in the number of keys. -/

namespace VASS.Ordinary.Raw.Terminal.Outer

open Travel Linear Linear.Ordered Linear.Grouping Store Exchange

variable {d L M V N B p q r k n s h T : ℕ} {G K Q w u v l g : List (Arc d)}
    {W F D : Finset (Fin d)} {H : Space d} {x y z : Config d}
    {A C : Chunk d} {i j : Fin d} {f : ℕ → ℕ}
    {a b P : ℕ} {Y : Site d} {t : List (Site d)} {β : Stock d}

    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

namespace Private

theorem bridge_count (hc : Covered Q x.pc) (hx : x.stock i ≤ B)
    (hd : ∀ j ∈ D, Plane.Parallel Q i j) (hr : ∀ j ∈ D, Plane.Parallel Q j i)
    (hv : BoundUpdates Q L) (hdim : d ≤ L) (hl : Q.length ≤ L)
    (hk : T + radius L*L ≤ B)
    (hy : Seen Q x i B y) (hw : Run (strip Q x D i B) y w z)
    (hb : Limited (strip Q x D i B) y w i T)
    (ht : ComponentRoute (strip Q x D i B) y w z js bs)
    (hm : ∀ e ∈ bs, ∃ N, Moves Q (control B e.src) i N (radius L)) :
    js.length ≤ Exchange.count L := by
  classical
  let F := (Q.map Arc.src).toFinset
  let M := radius L
  let S := bs.toFinset
  have h (a : ↥S) :
      ∃ z, ∃ k : Name d (M*L) M, Seen Q x i B z ∧ z.pc = a.val.src ∧
        z.stock i ≤ T ∧ control B z.pc ∈ F ∧ Key Q D i B L M z k := by
    have ha := List.mem_toFinset.mp a.property
    obtain ⟨s,t,z,eq,hu,hp⟩ := bridge_source hw (ht.itinerary.bridges ha)
    have he : Store.project B a.val ∈ Q := (edge_facts (strip_sub (ht.bridges ha))).1
    have hp' : (Store.project B a.val).src = control B z.pc := by rw [hp];rfl
    obtain ⟨k,hn⟩ := key (y := z) (by rw [hp]; exact hm _ ha) L D
      (Q := Q) (B := B) (M := M) (i := i)
    obtain ⟨u,hu'⟩ := hy
    exact ⟨z,k,⟨_,hu'.append (hu.mono strip_sub)⟩,hp,hb _ _ _ eq hu,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,hp'⟩),hn⟩
  choose g k hg hp hb' hf hn using h
  let code : ↥S → ↥F × Name d (M*L) M := fun a => (⟨_,hf a⟩,k a)
  have hinj : Function.Injective code := by
    intro a b e
    have hp' : control B (g a).pc = control B (g b).pc := congrArg (fun x => x.1.val) e
    have he : k a = k b := congrArg Prod.snd e
    have hu := same hc hx hd hr hv (hg a) (hg b) (hb' a) (hb' b) hk hp' (hn a) (he.symm ▸ hn b)
    rw [hp,hp] at hu
    have ha := List.mem_toFinset.mp a.property
    have hb := List.mem_toFinset.mp b.property
    exact Subtype.ext (bridge_eq hw.walk (ht.itinerary.bridges ha) (ht.itinerary.bridges hb)
      (ht.separates _ ha) (ht.separates _ hb) hu)
  have he := Fintype.card_le_of_injective code hinj
  simp only [Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
    S,List.toFinset_card_of_nodup ht.distinct] at he
  have hf : F.card ≤ Q.length := by simpa [F] using List.toFinset_card_le (Q.map Arc.src)
  rw [ht.length]
  exact Nat.succ_le_succ (he.trans (Nat.mul_le_mul (hf.trans hl)
    (Nat.add_le_add (Nat.mul_le_mul_right _ hdim) le_rfl)))

end Private
end VASS.Ordinary.Raw.Terminal.Outer
