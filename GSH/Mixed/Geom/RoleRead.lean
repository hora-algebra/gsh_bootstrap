module

public import GSH.Mixed.Geom.RoleAppears
public import GSH.Mixed.Geom.PanelRead

@[expose] public section

/-! The actual high service supplies all fields of the middle
comparison. No additional hypothesis about low announcements
or mates is used. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

variable {e : Line C a} {k : First e} {r : Level k}
    {i : Int} {b j : Nat}

open CountClock
variable {q u v : Int} {N : r.System Y c}
    {l l' w : N.Arm} {src : N.Sender} {tgt : N.Receiver}
    {α : k.Opening} {β : k.Closing} {γ : k.Label}
    {Aux : Type}

variable {s : GSH.Sites.Scale} {ρ : Pitch r.plan}
    {δ : Int} {F : Geom.Run A} {P : Area k} {reserve : Nat} {letter : A}
    {witness : Defaults D M V}


open Geom Geom.Tape Cold Machine
variable {g : RawScale} {R : Raw A g} {W : Geom.Control R} {pin : Pins W}
    {word word' : Word A} {j₀ i₀ a₀ c₀ n₀ h₀ b₀ : Nat} {C₀ : Code A M}
    {o : Run A → Prior → Incidence.Record D M V b Aux}
    {t : Incidence.Program A M V D b Aux g.d}
    {A₀ : Almanac T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {Z : Panel W word T t} {Q B : Group A}

open Boundary
variable {o' : Run A → Prior → Incidence.Record D M V b Aux}
    {t' : Incidence.Program A M V D b Aux g.d}
    {Z' : Panel W word' T t'}
    {Y₀ Y₁ : Timeline T R s C₀ h₀ (Incidence.Record D M V b Aux)}
    {B₀ : Panel W word T Y₀.text} {B₁ : Panel W word' T Y₁.text}
    {left right left' right' start finish start' finish' : Nat}
namespace PanelRead
variable (tag : PanelRead N W witness o) (other : PanelRead N W witness o')
include tag other


theorem coherent (old : Z.Actual o) (new : Z'.Actual o')
    (cp : N.Pair l w) (eq : (Z.run.count R:Int)=l.face.sum N.s w.face x)
    (dp : N.Pair l' w) (eq' : (Z'.run.count R:Int)=l'.face.sum N.s w.face y)
    (qeq : Z.run.q=Z'.run.q) : Z.ref.CoreEq Z'.ref := by
  unfold PortRef.CoreEq
  rw [tag.packet old,other.packet new,Reading.same cp eq dp eq',qeq]
  rfl

theorem roles (clk : Clock D a) (ctrl : Counted W N)
    (high : HighOrigin pin word o Y₀ start left right finish i₀)
    (high' : HighOrigin pin word' o' Y₁ start' left' right' finish' j₀)
    (see : TwinSuffix T W word word' right right' o o' Y₀.text Y₁.text)
    (one : Occupies pin o B₀ left right) (two : Occupies pin o' B₁ left' right')
    (first : N.Contact (B₀.run.count R) x (.long l) (.long w))
    (next : N.Contact (B₁.run.count R) y (.long l') (.long w))
    (ls : N.shifted l.tag) (ls' : N.shifted l'.tag) (rs : N.shifted w.tag)
    (agree : N.plain w.tag=false → l.tag=w.tag ∧ l'.tag=w.tag) :
    RoleSeam h₀ Y₀.text Y₁.text (W.coord word right) (W.coord word' right') i₀ j₀ :=
  high.with_roles high' see ctrl tag.raw (r.turn clk) one two first next ls ls' rs agree
    (fun cp dp => tag.coherent other one.actual two.actual cp first.equation dp next.equation)

end PanelRead
end
end GSH.Fixture

