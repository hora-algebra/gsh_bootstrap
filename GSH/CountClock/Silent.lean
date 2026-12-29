module

public import GSH.CountClock.Single
public import GSH.Ages.Single

@[expose] public section

/-!
A short high edge is compatible with any ordinary, extra
or shifted opposite high edge. This covers negative ages
at a trimmed input and the conversion to natural counts.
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

variable {s : M.Sender} {tgt : M.Receiver}


theorem quiet_left (u : Sender.valid (M:=M) (.short x)) (v : tgt.valid)
    (h : tgt.inc=none) (z : Int) :
    M.table.read (x+tgt.age+z*M.s.period)=Status.blank := by
  have r : M.Contact (x+tgt.age+z*M.s.period) z (.short x) tgt :=
    ⟨u,v,by rw [Sender.literal]⟩
  rw [r.reads (by intro i e;cases e),intended,h];rfl

theorem quiet_right (u : s.valid) (v : tgt.valid) (h : s.inc=none)
    (q : tgt.slot=none) (z : Int) :
    M.table.read (s.age+tgt.age+z*M.s.period)=Status.blank := by
  have r : M.Contact (s.age+tgt.age+z*M.s.period) z s tgt := ⟨u,v,rfl⟩
  have e : tgt.inc=none := by cases tgt <;> first | rfl | cases q
  rw [r.reads (by intro i _;rw [q];simp),intended,h,e]
  rfl

theorem start (M : Machine p D U c) : M.table.read 0=.blank := by
  have r := quiet_left (M:=M) (x:=0) (tgt:=.short 0)
    ⟨by decide,p.bottom.xn⟩ ⟨Int.le_refl _,by have := M.s.cp;omega⟩ rfl 0
  simpa [Receiver.literal] using r

theorem readNat (M : Machine p D U c) (h : M.table.read n=.blank) :
    M.table.kind n.toNat=.passive := by
  unfold Table.kind
  by_cases a : n≤0
  · rw [show (n.toNat:Int)=0 by omega,M.start]
    rfl
  · rw [Int.toNat_of_nonneg (by omega),h]
    rfl

theorem signedQuiet (v : tgt.valid) (h : tgt.inc=none)
    (lo : -1≤x) (hi : x≤p.Z) (z : Nat) :
    M.table.kind (x+tgt.age+z*M.s.period).toNat=.passive :=
  M.readNat (quiet_left ⟨lo,hi⟩ v h z)

theorem extraQuiet (lo : 0≤y) (hi : y≤1500*M.s.base)
    (band : p.bottom.band y) (test : M.window.useful M.s y)
    (low : -1≤x) (last : x≤p.Z) (z : Nat) :
    M.table.kind (x+y+z*M.s.period).toNat=.passive := by
  have a := signedQuiet (M:=M) (tgt:=.extra y) ⟨lo,hi,band,test⟩ rfl low last z
  rwa [Receiver.other] at a

end Machine
end
end GSH.CountClock

