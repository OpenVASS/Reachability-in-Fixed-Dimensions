import Proofs.Upper.VisitRule.Rank

/-! Store an accumulated scalar starting at zero. Changing the
physical ports between solutions does not alter the control codes. -/

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

open Store

def packAt (B : ℕ) (x : Config d) (a : ℤ) : Config d := ⟨pack B x.pc a,x.stock⟩

theorem relabel (h : Run G x w y) (a : ℤ)
    (hb : ∀ u v, w = u ++ v → (a+cost f u).natAbs ≤ B) :
    ∃ v, Run (product G f B) (packAt B x a) v (packAt B y (a+cost f w)) ∧
      v.map (project B) = w := by
  induction h generalizing a with
  | nil => exact ⟨[],by simp only [cost_nil,add_zero];exact .nil _,rfl⟩
  | @cons x z y e w he hf h ih =>
    have h₁ : a.natAbs ≤ B := by simpa using hb [] _ rfl
    have h₂ : (a+pairing f e.change).natAbs ≤ B := by simpa using hb [e] w rfl
    have hb' : ∀ u v, w = u ++ v → (a+pairing f e.change+cost f u).natAbs ≤ B := by
      rintro u v rfl
      rw [add_assoc,← cost_cons]
      exact hb (e::u) v rfl
    obtain ⟨v,hv,hp⟩ := ih _ hb'
    rw [cost_cons,← add_assoc]
    refine ⟨_,.cons (lift_mem he h₁ h₂) ?_ hv,?_⟩
    · exact ⟨congrArg (fun p => pack B p a) hf.1,
        congrArg (fun p => pack B p (a+pairing f e.change)) hf.2.1,hf.2.2⟩
    · rw [List.map_cons,project_lift h₁ h₂,hp]

theorem forget_at {a : ℤ} (ha : a.natAbs ≤ B) (b : Stocking d) :
    forget B (atStock (packAt B x a) b) = atStock x b := by
  simp [forget,atStock,packAt,control_pack _ ha]

theorem reduce (h : Run J.graph J.start J.word J.finish) (hv : BoundUpdates J.graph L)
    (hs : J.graph.length * width B ≤ Q)
    (ha : ∃ c, SimpleCycle J.graph c ∧ cost f c ≠ 0)
    (hb : ∀ u v, J.word = u ++ v → (cost f u).natAbs ≤ B) :
    ∃ K, Reduced J K L Q := by
  have h₁ : (0 : ℤ).natAbs ≤ B := Nat.zero_le _
  have h₂ := hb J.word [] (List.append_nil _).symm
  have he := relabel (B := B) (f := f) h 0 (by simpa using hb)
  rw [zero_add] at he
  obtain ⟨w,hw,_⟩ := he
  let K : Journey d := ⟨product J.graph f B,w,packAt B J.start 0,packAt B J.finish (cost f J.word)⟩
  refine ⟨K,hw,rfl,rfl,(length_bound ..).trans hs,?_,cycleRank_store B ha,?_⟩
  · intro e he i
    exact hv _ (edge_facts he).1 i
  · rintro a b k ⟨u,hu,hl⟩
    have hp : Run J.graph (forget B (atStock (packAt B J.start 0) a))
        (u.map (project B)) (forget B (atStock (packAt B J.finish (cost f J.word)) b)) :=
      MultiStore.down_run (G := J.graph) (fs := [f]) (B := B) (List.Subset.refl _) hu
    rw [forget_at h₁,forget_at h₂] at hp
    exact ⟨_,hp,by rw [List.length_map];exact hl⟩

end VASS.Ordinary.Raw
