module

public import GSH.CountSupply.Color

@[expose] public section

/-! Simultaneous availability and both physical bounds. -/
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

variable {s : M.Sender} {tgt : M.Receiver}

theorem Left.code (u : M.Left l) (v : M.name l.tag=.inr h) :
    p.priority h (M.ξ l.tag) ∧ p.bottom.long h (l.face.age M.s) ∧
    Mix.Carry.Close p.bottom.T (l.face.age M.s) (p.center h) (p.bottom.T/1000) := by
  have a := (u.toClean.shift v).1
  have b := (Mix.Carry.Close.of_eq_mod (Mix.Residues.down u.seed p.td)).trans a.2.2.2.2
  rw [Int.zero_add] at b
  exact ⟨a,u.long v,b⟩

theorem Left.residue (u : M.Left l) : l.face.age M.s%p.B=M.ξ l.tag%p.B :=
  Mix.Residues.down u.seed p.bd

structure Positioned (M : Machine p D U c) (n z : Int) (h : H)
    (l w : M.Arm) : Prop extends M.Diagonal n 0 (.inr h) l w where
  exact : l.face.age M.s+w.face.age M.s=n
  phase : l.face.age M.s%p.B=z%p.B
  chosen : M.plain l.tag=M.s.plain n
  start : 8*M.s.C≤l.face.age M.s ∧ l.face.age M.s<2*M.s.base
  finish : 8*M.s.C<w.face.age M.s ∧ w.face.age M.s<1502*M.s.base

theorem high_available (M : Machine p D U c) (n : Int)
    (wide : 30*M.s.C≤n) (short : M.s.theta n<1000)
    (h : H) (legal : p.legal h) (z : Int)
    (plain : p.plain (p.tag h)=M.s.plain n)
    (shade : p.usable n (p.tinted h))
    (group : Compare.exclude (M.report n)≠some (p.exposed h))
    (active : p.plain (p.tag h)=false → M.occupied n≠some (p.informed (p.tag h)).1)
    (aux : U) :
    M.Supply (fun t => (M.data t).extras=aux ∧
      ∃ l w, l.tag=t ∧ M.Positioned n z h l w) := by
  obtain ⟨ξ,k,e⟩ := request h z plain legal shade
  apply (M.high_supply n wide short h plain (highPrepared h group active) e aux).mono
  rintro t ⟨a,b,l,w,f,d⟩
  have u := d.total
  rw [Int.zero_mul,Int.add_zero] at u
  refine ⟨a,l,w,f,d,u.symm,?_,?_,(d.left.high h d.primary).span,(d.right.high h d.other).span⟩
  · rw [d.left.residue,f,b,k]
  · rw [Machine.plain,d.primary];exact plain

theorem high_offer (M : Machine p D U c) (room : 9<c) (n : Int)
    (wide : 30*M.s.C≤n) (short : M.s.theta n<1000)
    (h : H) (legal : p.legal h) (z : Int)
    (plain : p.plain (p.tag h)=M.s.plain n)
    (shade : p.usable n (p.tinted h))
    (group : Compare.exclude (M.report n)≠some (p.exposed h))
    (active : p.plain (p.tag h)=false → M.occupied n≠some (p.informed (p.tag h)).1)
    (aux : U) :
    ∃ l w, M.Positioned n z h l w ∧ (M.data l.tag).extras=aux := by
  obtain ⟨t,e,l,w,k,d⟩ := (M.high_available n wide short h legal z plain shade group active aux).first room
  exact ⟨l,w,d,by rw [k,e]⟩

theorem short_available (M : Machine p D U c) (n x : Int)
    (earlier : -1≤x) (small : x≤p.Z) (fits : x≤n) (less : n<30*M.s.C) :
    M.Contact n 0 (.short x) (.short (n-x)) := by
  refine ⟨⟨earlier,small⟩,⟨by omega,by have := M.s.cp;omega⟩,?_⟩
  rw [Sender.literal,Receiver.literal,Int.zero_mul];omega

end Machine
end
end GSH.CountClock

