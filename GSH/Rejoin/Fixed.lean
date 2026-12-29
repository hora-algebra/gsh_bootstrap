module

public import GSH.Rejoin.Narrow

@[expose] public section

/-! For unshifted angular agreement the true displacement from
the Startup.scalar to the break is shared. Short reads need no index. -/
set_option autoImplicit false
namespace GSH.Rejoin
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
variable {b a : Nat}
open GSH.Survey GSH.Startup
variable {area : Nat} {W : Control R} {w : Word A} {o : Run A → Prior → Y}
    {U : Panel W w T t}
open Dispatch Terminal
variable {J I Z : Type} {a₀ : Beacon.Tables p} {l₀ c₀ : Nat}
    {D : Beacon.Ports a₀ l₀} {γ : Orbit.Lamp A}
    {C₀ : Necklaces.Equipment S D γ.Q} {π : CountClock.Plan J H S.tag}
    {N : CountClock.Machine π I Z c₀} {B : Circuit γ C₀ N} {ρ : CountClock.Pitch π}
    {j₀ u₀ : Int} {E₀ : Terminal.Early γ C₀}
variable {ν : Int} {f : High.Line A} {table : Y → Intervals.Table s S}
variable {c : Sample A M Y s g} {v : Terminal.Survey A}
open Mix.Tiles
open High Mix.Period
variable {C₁ : Wiring.Harness C₀ π} {h₀ h₁ : S.tag} {opt : Option S.tag}
  {β x₁ x₂ : Int} {family : High.Family K.n}

variable {b₀ n₂ : Nat} {ha : WellFormed L t} {P₀ : Pins W}
    {ι : Type}

variable {d₁ i' j' q' r' n' a' b' n₁ k₁ k₂ : Nat}
  {w' : Word A} {o' : Run A → Prior → Y} {hb : WellFormed L u}
  {v' : Terminal.Survey A} {c' : Sample A M Y s g}
  {f' : High.Line A} {x' y' z₁ z₂ β' : Int}
variable {e' : Int} {α α' : Int}

namespace Joint
variable (h : Joint F B t u i i' j j' q r r' f f' c c' h₀ β β' y 0 0)
include h

theorem length : Startup.span F t i r=Startup.span F u i' r' := by
  simpa using h.different

theorem clocks : (r:Int)-(i+(β+y))=(r':Int)-(i'+(β'+y)) := by
  rw [h.old.sum,h.new.sum,Startup.scalar,Startup.scalar]
  exact h.length

theorem active (size : Stage F B W) (short : L≤80*g.base)
    (l : LitSuffix T W w b o t) (r₀ : LitSuffix T W w' b' o' u)
    (lo : W.coord w b=j) (hi : W.coord w' b'=j')
    (long : π.Z<Startup.span F t i r) :
    (reply F B t i r c).informed=true ∧ (reply F B u i' r' c').informed=true := by
  have s₀ := h.old.point
  have s₁ := h.new.point
  have := h.old.width
  have := h.new.width
  exact ⟨h.first.after l short size.interval size.early (by omega)
      (Nat.le_of_lt (h.old.shortLook size h.first lo).2) long,
    h.second.after r₀ short size.interval size.early (by omega)
      (Nat.le_of_lt (h.new.shortLook size h.second hi).2) (by rwa [←h.length])⟩

theorem delayed (size : Stage F B W) (yes : (reply F B t i r c).later=true)
    (x : Int) (lo : -(300*B.Ys)≤x) (hi : x≤300*B.Ys) :
    B.jump (reply F B t i r c) x=B.jump (reply F B u i' r' c') x := by
  have act := (h.first.later.mp yes).2
  have yes' := (h.switch size).symm.trans yes
  have ext := h.old.relative size h.first h.second h.new h.right h.meet.toSuffix
    (x:=B.reach) (.inr rfl)
  rw [Circuit.jump,Circuit.jump,ext,h.first.east yes (by omega) (by omega),
    h.second.east yes' (by omega) (by omega)]
  have := size.step
  have := h.old.point
  have := h.old.width
  have := Startup.scalar F t i
  have := size.reach
  have := h.last
  have := size.delay
  have := B.size;have := B.wide;have := B.high
  rw [distance (S:=S) h.meet.toSuffix (x:=r+ -x) (x':=r'+ -x) (by omega) (by omega)]

theorem fixed (size : Stage F B W)
    (enabled : π.Z<Startup.span F t i r →
      (reply F B t i r c).informed=true ∧ (reply F B u i' r' c').informed=true)
    (small : (reply F B t i r c).later=true → (q:Int)≤γ.Q →
      π.Z<Startup.span F t i r →
      B.rechecks (reply F B t i r c) (reply F B u i' r' c') (β+y) (β'+y))
    (big : B.promise h₀ (reply F B t i r c) (β+y) y)
    (send : TPoint B.Ys → ι) :
    B.calls send none (F.zeta t i) (some (reply F B t i r c))=
    B.calls send none (F.zeta u i') (some (reply F B u i' r' c')) := by
  rw [←h.old.sum,←h.new.sum]
  have ss : (reply F B t i r c).represent N h.first.tone (Startup.span F t i r) := by
    simpa only [Startup.scalar,Startup.span] using (h.first.timed (ρ:=h.first.tone) rfl)
  have tt : (reply F B u i' r' c').represent N h.first.tone (Startup.span F t i r) := by
    rw [h.length,Startup.span,←Startup.scalar]
    exact h.second.timed rfl
  have msg : Terminal.informed C₀ N ι (β+y) (some (reply F B t i r c))=
      Terminal.informed C₀ N ι (β'+y) (some (reply F B u i' r' c')) := by
    rcases (show π.Z<Startup.span F t i r ∨ Startup.span F t i r≤π.Z by omega) with long|short
    · exact Circuit.announce C₀ ι ss tt ((enabled long).1.trans (enabled long).2.symm)
        h.old.left h.new.left h.right
    rw [h.first.quiet short,h.second.quiet (by rwa [←h.length])]
  rw [Circuit.calls,Circuit.calls,msg]
  congr 1
  cases yes : (reply F B t i r c).later
  · rw [Circuit.terminal,Circuit.terminal,B.vacantBallot yes,
      B.vacantBallot ((h.switch size).symm.trans yes)]
  have s₀ := h.openSeal size yes
  have wide := B.staticAgreement s₀ (ss.2.trans tt.2.symm) rfl h.new.left big
  apply wide.fixed _ send
  rcases (show γ.Q<(q:Int) ∨ (q:Int)≤γ.Q by omega) with large|narrow
  · exact B.off (fun _ _ _ => B.noSmall (by rw [ss.1];exact large))
      (fun _ _ _ => B.noSmall (by rw [tt.1];exact large))
  rcases (show π.Z<Startup.span F t i r ∨ Startup.span F t i r≤π.Z by omega) with long|short
  · exact small yes narrow long
  exact B.off (fun _ _ _ => h.first.no_small short _ _ _ _)
    (fun _ _ _ => h.second.no_small (by rwa [←h.length]) _ _ _ _)

end Joint

end
end GSH.Rejoin
