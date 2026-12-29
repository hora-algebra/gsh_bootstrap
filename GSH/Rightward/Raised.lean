module

public import GSH.Rightward.Cover

@[expose] public section

/-! Data preserved by a lifted positive right. Even if there was
a deletion strictly before it the count from the right is unchanged. -/
set_option autoImplicit false
namespace GSH.Rightward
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


variable {G : Board K H Y g.d} {φ : H → H} {goal : Call p M V}

open Assimilation
variable {veto : Int → Prop} {key key' : P.J}
variable {mc mc' : Int}


open Rejoin Terminal.Circuit Wiring CountClock
variable {ℓ₀ ℓ₁ tail₀ tail₁ pad₀ pad₁ m₀ m₁ : Int} {v₀ v₁ v₂ : N.Arm} {a₂ a₃ a₄ : H}

open Necklaces
variable {G₀ : Run A} {later₀ : Int} {θ : Nat}

variable {σ : Pitch π} {ω : Int}
open Departing Boundary
variable {m p₁ x₀ k₀ : Nat}

variable {slack x₃ k₃ : Nat}
open GSH.Sites
variable {len x₁' x₂' z₁' z₂' : Int}

structure Raised (T : Action A M V) (R : Raw A g) (B : Circuit γ C₀ N)
    (C₁ : Harness C₀ π) (t : Tape A M Y g.d) (j : Nat) (h₀ : S.tag)
    (ρ : Pitch π) (f : High.Line A) (r : Nat) (a₄ : H) (v₂ : N.Arm) : Prop where
  kind : (S.F.info h₀).1=.positive
  sight : Circuit.Sight (line R.letter (letters t)) (plainAt T R t) j (10*B.Ys) ρ f r
  outlet : Outlet C₁ N B.reg ρ f B.step r j h₀ a₄ v₂
  edge : Edge ρ r j (v₂.face.age N.s)
  age : directedAge R ρ.q.toNat (shift f r) r j=v₂.face.age N.s

namespace Raised
variable (p₀ : Raised T R B C₁ t j h₀ ρ f r a₄ v₂)
include p₀

theorem code : Coded C₀ h₀ ρ.q f j := by
  obtain ⟨_,pat⟩ := p₀.outlet.legal
  exact Departing.coded pat p₀.kind

theorem east (F : Almanac T R s C L Y) (y : Int) :
    B.Eastward C₁ (line R.letter (letters t)) (F.grid t) ρ f r j y h₀ :=
  .inr ⟨p₀.kind,a₄,v₂,p₀.outlet,p₀.edge⟩

theorem moved (h : Window F B t u j j') (limit : Limited T R B t j) (pos : r+j'=r'+j) :
    Raised T R B C₁ u j' h₀ ρ (shift f ((j:Int)-j')) r' a₄ v₂ := by
  have dst := p₀.outlet
  have d : (r':Int)-j'=r-j := by omega
  refine ⟨p₀.kind,h.full limit p₀.sight (by omega),
      ⟨dst.valid,dst.name,dst.tag,?_,by rw [d];exact dst.colors,by rw [d];exact dst.veto⟩,?_,?_⟩
  · obtain ⟨a,l⟩ := dst.legal
    refine ⟨a,Pattern.covariant ?_ p₀.sight.least⟩
    rw [show (j:Int)-j'+j'=j by omega]
    exact l
  · unfold Edge;rw [d];exact p₀.edge
  have eq : shift (shift f ((j:Int)-j')) r'=shift f r := by
    funext x;unfold shift;congr 1;omega
  rw [eq,directedAge,show (j':Int)-r'=j-r by omega]
  exact p₀.age

end Raised

def Form (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (t : Tape A M Y g.d) (j : Nat) (h₀ : S.tag) (y : Int) :=
  (Quiet F B t j h₀ ∧ B.exam (line R.letter (letters t)) (plainAt T R t) (F.grid t) j h₀ ∧
    ∃ family, (S.F.info h₀).1=.ordinary family) ∨
  ((∀ a, (S.F.info h₀).1≠.ordinary a) ∧ (S.F.info h₀).1≠.positive ∧
    ∃ ρ f ω, ShortView F B t j h₀ y ρ f ω) ∨
  ∃ ρ f r a₄ v₂, Raised T R B C₁ t j h₀ ρ f r a₄ v₂

structure End (F : Almanac T R s C L Y) (B : Circuit γ C₀ N) (C₁ : Harness C₀ π)
    (t : Tape A M Y g.d) (j : Nat) (h₀ : S.tag) (y : Int) : Prop where
  seen : Circuit.Receiver S (F.grid t) j h₀ y
  reads : ∀ f, Same 0 (30*S.F.N) (fromGap R.letter t j) f → S.G.right h₀ f y
  form : Form F B C₁ t j h₀ y

namespace End
variable (a₀' : End F B C₁ t j h₀ y)
include a₀'

theorem right : S.G.right h₀ (fromGap R.letter t j) y :=
  a₀'.reads _ (fun _ _ _ => rfl)

theorem active :
    B.Arriving C₁ (line R.letter (letters t)) (plainAt T R t) (F.grid t) j y h₀ none := by
  rcases a₀'.form with ⟨qu,exam,_⟩|⟨_,_,ρ,f,ω,p⟩|⟨ρ,f,r,a₄,v₂,p⟩
  · exact .inl ⟨rfl,exam,qu.1.ban⟩
  · exact .inr ⟨ρ,f,ω,p.sight,.inl p.real⟩
  · exact .inr ⟨ρ,f,r,p.sight,p.east F y⟩

theorem moved (stage : Stage F B W) (h : Window F B t u j j')
    (limit : Limited T R B t j) (limit' : Limited T R B u j') :
    End F B C₁ u j' h₀ y := by
  refine ⟨h.receiver a₀'.seen,?_,?_⟩
  · intro f word
    apply a₀'.reads
    intro z lo hi
    have := B.high;have := B.wide;have := ample h.fit
    exact (h.word (x:=j+z) (x':=j'+z) (by omega) (by omega) (by omega)).trans (word _ lo hi)
  rcases a₀'.form with ⟨qu,exam,ord⟩|⟨a,b,ρ,f,ω,p⟩|⟨ρ,f,r,a₄,v₂,p⟩
  · exact .inl ⟨h.quiet limit' qu,h.exam stage limit' exam,ord⟩
  · exact .inr <| .inl ⟨a,b,ρ,_,ω+j'-(j:Int),h.backup limit a₀'.seen p (by omega)⟩
  have := p.sight.long;have := B.size
  exact .inr <| .inr ⟨ρ,_,r+j'-j,a₄,v₂,p.moved h limit (by omega)⟩

end End
end
end GSH.Rightward
