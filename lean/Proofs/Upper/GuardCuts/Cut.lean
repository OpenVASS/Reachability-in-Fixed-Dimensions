import Statements.GuardCuts
import Proofs.Upper.Served.Reserve
import Proofs.Upper.PortJoin.Join

namespace VASS.Ordinary.Raw.Cut

open Chain Journey
variable {d L D F E M N B t n : ℕ}
    {G H u v w : List (Arc d)} {x y z : Config d}
    {J K : Journey d} {S : Finset (Fin d)}
    {i j : Fin d} {π : Price d}

structure Live (L : ℕ) (S : Finset (Fin d)) (J : Journey d) : Prop where
  served : Served L J
  other : ∀ i, i ∉ S → Reserved J L i

theorem Live.first (h : Live L S ⟨G,u++v,x,z⟩) (hu : Run G x u y)
    (hv : Run G y v z) : Live L S ⟨G,u,x,y⟩ := by
  refine ⟨h.served.first hu hv,fun i hi => ?_⟩
  exact (h.other i hi).cut h.served.updates (u := []) (v := u) (w := v) rfl (.nil _) hv

theorem Live.last (h : Live L S ⟨G,u++v,x,z⟩) (hu : Run G x u y)
    (hv : Run G y v z) : Live L S ⟨G,v,y,z⟩ := by
  refine ⟨h.served.last hu hv,fun i hi => ?_⟩
  exact (h.other i hi).cut h.served.updates (u := u) (v := v) (w := [])
    (List.append_nil _).symm hu (.nil _)

theorem Live.remove (h : Live L S J) (i : Fin d) :
    Live L (S.erase i) (inflate J i (J.word.length*L)) := by
  refine ⟨h.served.inflate _ _,?_⟩
  intro j hj
  by_cases e : j = i
  · subst j
    exact reserve_self ..
  exact (h.other j (fun he => hj (Finset.mem_erase.mpr ⟨e,he⟩))).inflate _ _

theorem crossing (h : Run G x w z) (P : Config d → Prop) (hx : ¬P x) (hz : P z) :
    ∃ u a v y t, w = u ++ a::v ∧ Run G x u y ∧ Run G y [a] t ∧ Run G t v z ∧
      ¬P y ∧ P t := by
  induction h with
  | nil => exact (hx hz).elim
  | @cons x y z a w ha hf hw ih =>
    by_cases hy : P y
    · exact ⟨[],a,w,x,y,rfl,.nil _,.single ha hf,hw,hx,hy⟩
    obtain ⟨u,b,v,r,t,rfl,h₁,h₂,h₃,hr,ht⟩ := ih hy hz
    exact ⟨a::u,b,v,r,t,rfl,.cons ha hf h₁,h₂,h₃,hr,ht⟩

theorem once (h : Live L S ⟨G,w,x,z⟩) (hd : d ≤ L) (P : Config d → Prop)
    (hl : ∀ u y, Live L S ⟨G,u,x,y⟩ → ¬P y → HasPorts ⟨G,u,x,y⟩ D)
    (hr : ∀ v t, Live L S ⟨G,v,t,z⟩ → P t → HasPorts ⟨G,v,t,z⟩ E) :
    HasPorts ⟨G,w,x,z⟩ (D+E+L+8) := by
  by_cases hx : P x
  · exact (hr _ _ h hx).enlarge (by omega)
  by_cases hz : P z
  · obtain ⟨u,a,v,y,t,he,hu,ha,hv,hy,ht⟩ := crossing h.served.run P hx hz
    change w = u ++ a::v at he
    subst w
    have h₁ := hl _ _ (h.first hu (ha.append hv)) hy
    have h₂ := hr _ _ ((h.last hu (ha.append hv)).last ha hv) ht
    have h₃ := HasPorts.fixed ha h.served.updates hd (Nat.le_add_right L 6)
      (by simp) (by omega)
    exact (h₁.join (h₃.join h₂)).enlarge (by omega)
  exact (hl _ _ h hz).enlarge (by omega)

end VASS.Ordinary.Raw.Cut
