module

public import GSH.CountSignal.Priority

@[expose] public section

/-!
Unilateral count tests in sect. 15. Tests use the count alone
with the colors and the exposure group of an angular name.
No data of the receiver's partner are needed.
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

open Mix
variable {i f : X} {g : Group}

theorem room (p : Plan E H X) : 1000*p.Z≤p.bottom.T := by
  have := p.bottom.large; have := p.bottom.bp;have := p.bottom.yn;omega

theorem nearC (M : Machine p D U c) : p.Z≤M.s.C :=
  Int.le_trans (Int.le_of_lt p.large.1) M.s.wc

theorem nearStep (M : Machine p D U c) : p.Z≤M.s.step :=
  Int.le_trans M.nearC (Int.le_of_dvd M.s.stepPos (Int.dvd_trans M.s.bottom M.s.center))

def trigger (M : Machine p D U c) (n : Int) (i : X) :=
  Carry.Close p.bottom.T n (p.tint (p.exposure i).2) (p.bottom.T/100) ∧
    M.window.gate M.s n

def banOrd (M : Machine p D U c) (n : Int) :=
  (∃ v, Carry.Close p.bottom.T n (p.tint v) (p.bottom.T/50)) ∧ M.window.suspect M.s n

def banPair (M : Machine p D U c) (y : Int) (i f : X) :=
  Carry.Close p.bottom.T y (p.tint (p.exposure i).2-p.tint (p.exposure f).2) (p.bottom.T/50) ∧
    M.window.suspectShift M.s (p.exposure f).1 y

def backup (M : Machine p D U c) (n : Int) :=
  (∃ v, Carry.Close p.bottom.T n (p.tint v) (p.bottom.T/30)) ∧
    ∀ s, Compare.checked s → M.window.test s ((Panes.Frame.slide M.s).R n) 19

theorem Left.trigger (u : M.Left l) (d : M.name l.tag=.inr h)
    (near : -p.Z≤n-l.face.age M.s ∧ n-l.face.age M.s≤p.Z) :
    M.trigger n (p.tag h) := by
  refine ⟨Gates.real_color (room p) near (u.code d).2.2,?_⟩
  have proj : M.window.book.tag l.tag=.inr (p.exposed h) := by rw [M.raw,d];rfl
  have := M.nearC
  have eq := M.window.signal u.localize.1 proj (u.high h d) u.comp
    (n:=n-l.face.age M.s) (by omega) (by omega)
  rw [show l.face.age M.s+(n-l.face.age M.s)=n by omega] at eq
  unfold Panes.Frame.gate Panes.Frame.pass
  rw [eq]
  exact fun s _ => ⟨_,u.localize.1.admits proj s,Close.refl (by decide)⟩

theorem ordinary (t : M.trigger n i) (near : -p.Z≤m-n ∧ m-n≤p.Z) :
    M.banOrd m := by
  have := M.nearStep
  exact ⟨⟨_,Gates.ordinary_color (room p) near t.1⟩,M.window.ordinary t.2 (by omega) (by omega)⟩

theorem positive (t : M.trigger n i) (u : M.Left l) (d : M.name l.tag=.inr h)
    (near : -p.Z≤n-l.face.age M.s-y ∧ n-l.face.age M.s-y≤p.Z) :
    M.banPair y i (p.tag h) := by
  have proj : M.window.book.tag l.tag=.inr (p.exposed h) := by rw [M.raw,d];rfl
  have := M.nearStep
  exact ⟨Gates.positive_color (room p) near t.1 (u.code d).2.2,
    M.window.positive t.2 u.localize.1 proj (u.high h d) u.comp (by omega) (by omega)⟩

end Machine
end
end GSH.CountClock
