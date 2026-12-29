module

public import GSH.CountSupply.Low

@[expose] public section

/-! An arbitrary right primary with the required residual field. -/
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


theorem low_seed (M : Machine p D U c) (n : Int) (wide : 200≤M.s.theta n)
    (d : D) (e : E) (right : p.vcode e=n%p.bottom.T) :
    ∃ ξ, p.demand (.inl (d,e)) (M.s.mode n) n ξ := by
  obtain ⟨ξ,q,u,v,w⟩ := p.bottom.low p.wp p.wide n
  have ord := (M.s.ordinary n).mpr (show 0≤M.s.theta n by omega)
  refine ⟨ξ,⟨⟨q,by intro k;cases k⟩,u,v,w.trans right.symm⟩,?_⟩
  exact fun bad => (bad ord).elim

theorem low_supply (M : Machine p D U c) (n : Int) (wide : 200≤M.s.theta n)
    (d : D) (e : E) (right : p.vcode e=n%p.bottom.T) (aux : U) :
    M.Supply (fun t => (M.data t).extras=aux ∧
      ∃ l w, l.tag=t ∧ M.Diagonal n (M.s.pads n) (.inl (d,e)) l w ∧ M.Deep n l w) := by
  obtain ⟨ξ,k⟩ := M.low_seed n wide d e right
  obtain ⟨q,t,e₀,_⟩ := script (M.lowPrepared n d e) k aux
  apply t.readyAt.mono
  rintro i ⟨α,β,x,y,v⟩
  exact ⟨by rw [v.data,e₀],v.low wide⟩

theorem low_offer (M : Machine p D U c) (room : 9<c)
    (n : Int) (wide : 200≤M.s.theta n)
    (d : D) (e : E) (right : p.vcode e=n%p.bottom.T) (aux : U) :
    ∃ l w, M.Diagonal n (M.s.pads n) (.inl (d,e)) l w ∧
      (M.data l.tag).extras=aux ∧ M.Deep n l w := by
  obtain ⟨t,h,l,w,lt,a,b⟩ := (M.low_supply n wide d e right aux).first room
  exact ⟨l,w,a,by rw [lt];exact h,b⟩

theorem low_width (M : Machine p D U c) (n : Int) : 0≤M.s.pads n := M.s.pads_nonneg n
end Machine
end
end GSH.CountClock

