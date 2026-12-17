import Proofs.Upper.ResidueStops.Congruence

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered

variable {d n k p q r L V h s U B E D S : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J W : Finset (Fin d)} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {j : Check d} {e b : List (Event d)}
  {R : List (Arc d) → Site d → Prop}

namespace Register

open Access
noncomputable section

variable {hd : 0 < D} {g : Digits d D} {f : Check d → Site d}

/-- The trace need only be a walk. R records the certificate required
at a position as a function of the prefix up to that position. -/
inductive Stops (G : List (Arc d)) : ℕ → List (Arc d) → ℕ → List (Site d) →
    (List (Arc d) → Site d → Prop) → Prop
  | nil (p R) : Stops G p [] p [] R
  | edge {a q w t R} : a ∈ G → Stops G a.dst w q t (fun u => R (a::u)) →
      Stops G a.src (a::w) q t R
  | stop {p q w t R} {Y : Site d} : Y.pc = p → R [] Y → Stops G p w q t R →
      Stops G p w q (Y::t) R

structure Coded (G : List (Arc d)) (hd : 0 < D) (S : ℕ) (p : ℕ) (w : List (Arc d))
    (r : ℕ) (t : List (Site d)) (R : List (Arc d) → Site d → Prop)
    (g : Digits d D) (q : ℕ) (e : List (Event d)) (f : Check d → Site d) : Prop where
  finish : original q = r
  route : Script (graph G hd) (pack p g) e q
  word : (bare e).map (projectArc original) = w
  sites : (marks e).map f = t
  distinct : ((marks e).map Check.name).Nodup
  names : ∀ j ∈ marks e, j.name < t.length
  control : ∀ j ∈ marks e, (f j).pc = original j.pc
  checks : ∀ j ∈ marks e, ∀ i, j.amount i = min ((f j).old i).toNat (allowance S)
  atStop : ∀ u j v, e = u ++ .stop j :: v → R ((bare u).map (projectArc original)) (f j)

theorem Coded.edge_step (ha : a ∈ G)
    (h : Coded G hd S a.dst w r t (fun u => R (a::u)) (shift hd a g) q e f) :
    Coded G hd S a.src (a::w) r t R g q (.edge (edge hd a g)::e) f := by
  refine ⟨h.finish,.edge (contains ha hd g) h.route,?_,h.sites,h.distinct,h.names,
    h.control,h.checks,?_⟩
  · rw [Layer.bare_edge,List.map_cons,proj,h.word]
  intro u j v hu
  cases u with
  | nil => simp at hu
  | cons b u =>
    obtain ⟨rfl,he⟩ := List.cons.inj hu
    rw [Layer.bare_edge,List.map_cons,proj]
    exact h.atStop u j v he

theorem Coded.printed (h : Coded G hd S x.pc w y.pc t R g q e f) :
    (CheckList.mk (graph G hd) original (pack x.pc g) q e f).Printed G x w y t D S :=
  ⟨original_pack ..,h.finish,length ..,fun _ ha => project ha,h.route,h.word,
    fun _ hv => difference (script h.route) hv,h.sites,h.distinct,h.control,h.checks⟩

end
end Register
end VASS.Ordinary.Raw.Terminal
