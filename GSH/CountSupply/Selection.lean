module

public import GSH.CountSupply.Script

@[expose] public section

/-!
Selection from an arbitrary complete supply. Charge by
the concrete copy, never by a purported origin.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}
variable {r : Ticket p D U} {i : Fin 2} {k : Fin c}
    {α β : M.Piece} {x₀ y₀ : M.Vector}


theorem prechecked (s : M.Script n v₀ r)
    (stage : i=p.stage v₀) {t : (M.kit.a.P i).T}
    (q : M.layout.Request (M.core.limb n) i v₀ r k t α β) :
    M.Clean ⟨i,t⟩ := by
  have a : M.name ⟨i,t⟩=v₀ := q.1
  have b : M.data ⟨i,t⟩=r := q.2.1
  refine ⟨by rw [a,b];exact s.valid,by rw [a];exact stage,?_⟩
  intro u e
  have f : i=0 := congrArg Sigma.fst e
  cases f
  have j : t=u := eq_of_heq (Sigma.mk.inj e).2
  subst u
  exact M.layout.granted q (s.ready.2 stage.symm)

structure Selected (M : Machine p D U c) (n : Int) (v : Name D E H)
    (r : Ticket p D U) (t : M.T) (α β : M.Piece) : Prop where
  plan : M.Script n v r
  name : M.name t=v
  data : M.data t=r
  clean : M.Clean t
  lhs : M.layout.Left t α
  rhs : M.layout.Right t β
  sum : M.layout.encode α+M.layout.encode β=M.core.limb n
  safe : ¬M.layout.banned t β
  fees : ¬M.window.book.costly (M.window.dec (M.s.comparison n)) t
  active : ¬M.stamps.veto t (M.s.fold n-M.stamps.mu t)

def Supply (M : Machine p D U c) (P : M.T → Prop) :=
  ∃ f : Fin c → M.T, (∀ i j, f i=f j → i=j) ∧ Mix.Small (fun j => ¬P (f j)) 9

theorem Supply.mono {P Q : M.T → Prop} (h : M.Supply P)
    (j : ∀ t, P t → Q t) : M.Supply Q := by
  obtain ⟨f,g,m⟩ := h
  exact ⟨f,g,m.implies (fun i b x => b (j _ x))⟩

theorem Script.selection (s : M.Script n v₀ r) :
    M.Supply (fun t => ∃ α β, M.Selected n v₀ r t α β) := by
  obtain ⟨m⟩ := M.layout.batch (M.core.limb n) (M.core.limbRange _) (p.stage v₀) v₀ r
  have a := m.sparse (M.window.cost (M.s.comparison n))
  have b := m.sparse (M.stamps.cost (M.s.fold n))
  refine ⟨m.whole,m.injective,(m.few.or (a.or b)).implies ?_⟩
  intro j failed
  apply byContradiction
  intro h
  have q := m.issued j
  exact failed ⟨m.left j,m.right j,s,q.1,q.2.1,prechecked s rfl q,
    q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2,fun v => h (.inl v),
    fun v => h (.inr (.inl v)),fun v => h (.inr (.inr v))⟩

end Machine
end
end GSH.CountClock

