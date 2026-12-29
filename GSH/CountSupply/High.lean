module

public import GSH.CountSupply.LowNames

@[expose] public section

/-!
Availability of high agreements. The true stage determines whether
to use a plain or an informed tag before selecting a name.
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


theorem Issued.high (v : M.Issued n (.inr h) r t α β x₀ y₀)
    (wide : 30*M.s.C≤n) (short : M.s.theta n<1000)
    (plain : p.plain (p.tag h)=M.s.plain n) :
    ∃ l w, l.tag=t ∧ M.Diagonal n 0 (.inr h) l w := by
  let l := M.sender n t α x₀ 0
  let w := M.receiver n t α β y₀ (M.s.quota n)
  have low : M.shifted t := ⟨h,v.name⟩
  obtain ⟨lo,hi⟩ := v.high_lead low
  have tag := shifted_high v.name
  have k := (M.window.highL v.west.1 tag).1
  have u := (M.window.highR v.east.1 tag).1
  obtain ⟨f,g,_,sum⟩ := M.s.high n (M.lead t α) (M.window.enc x₀)
     (M.window.enc y₀) wide short lo hi k u v.cells
  have ff : l.face.HighL M.s (M.mode t) := by rw [v.toSelected.mode];exact f
  have gg : w.face.HighR M.s (p.plain (p.tag h)) (M.mode t) := by
    rw [v.toSelected.mode,plain];exact g
  have no (d : D) (e : E) : M.name t≠.inl (d,e) := by rw [v.name];simp
  have ok₁ : M.Left l := by
    refine ⟨v.clean,v.lhs,v.west,rfl,rfl,fun i j k => (no i j k).elim,
      fun i j k => (no i j k).elim,fun h' q => ?_⟩
    exact ff
  have ok₂ : M.Right w := by
    refine ⟨v.clean,v.rhs,v.safe,v.east,v.tail _,rfl,Selected.shift,
      fun i j k => (no i j k).elim,?_⟩
    intro h' q
    have u : h=h' := Sum.inr.inj (v.name.symm.trans q)
    rw [←u];exact gg
  refine ⟨l,w,rfl,⟨ok₁,ok₂,rfl⟩,v.name,?_⟩
  rw [Int.zero_mul,Int.add_zero]
  exact sum.symm

theorem high_supply (M : Machine p D U c) (n : Int)
    (wide : 30*M.s.C≤n) (short : M.s.theta n<1000) (h : H)
    (plain : p.plain (p.tag h)=M.s.plain n)
    (prepare : M.Prepared n (.inr h))
    (demand : p.demand (D:=D) (.inr h) (M.s.mode n) n ξ) (aux : U) :
    M.Supply (fun t => (M.data t).extras=aux ∧ M.ξ t=ξ ∧
      ∃ l w, l.tag=t ∧ M.Diagonal n 0 (.inr h) l w) := by
  obtain ⟨q,t,e₀,e₁⟩ := script prepare demand aux
  apply t.readyAt.mono
  rintro i ⟨α,β,x,y,v⟩
  exact ⟨by rw [v.data,e₀],by rw [Machine.ξ,v.data,e₁],v.high wide short plain⟩

end Machine
end
end GSH.CountClock

