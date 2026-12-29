module

public import GSH.Mixed.Geom.CorridorBand

@[expose] public section

/-! The actual dispatch choice lies in the high lane. The
path's control hypotheses are needed only on the guarded
interval. -/
set_option autoImplicit false
namespace GSH.Startup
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
open GSH.Survey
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
variable {window origin : Nat} {proof : WellFormed L t} {G : Run A}
    {later₀ : Int} {P₀ : Pins W}

variable {family : High.Family K.n} {tag : S.tag} {lamp₀ : Orbit.Factors γ}
  {D₀ : Dispatch.Clock D lamp₀} {C₁ : Wiring.Harness C₀ π}
  {C₂ : Type} {cmd : Station.Calls p M V C₂ K.n} {J₀ : Instructions D M V}
  {display : Int → Prop} {screen : Grid} {sample : Option (Terminal.Survey A)}

open Incidence
variable {Aux : Type}
    {F₀ : Almanac T R s C L (Record D M V b Aux)}
    {t₀ : Program A M V D b Aux g.d} {o₀ : Run A → Prior → Record D M V b Aux}
    {p₀ : WellFormed L t₀} {span₀ : Nat → Prop} {name : Dispatch.Call p M V}
    {slot : Fin l₀} {z₀ k₀ : Int} {role : Physical.Role K.n} {assign : S.tag → Int → Int → Z}

variable {anchors : Dispatch.Lists p} {miss : Nat → Prop} {turn : Bool}
    {target costs slack : Nat} {Q : Fin l₀ → Int → Prop} {bit₀ : Bool}

variable {len₀ : Nat} {Q₀ : Type} {path : Path (F₀.line t₀)}
    {book : GSH.Control.Book Q₀} {post : Option Nat} {intervals : Intervals len₀}
    {input output : V} {action : HAction p M V} {seat : Seated W F₀ B}
    {asks : Dispatch.Call p M V → Fin l₀ → Int → Prop}


theorem center_select
    (view : (R.layout w).Offers (.high window))
    (text : t₀=W.project w T o₀)
    (size : L≤80*g.base) (small : seamMargin W≤s.R) (width : s.δ≤W.pre)
    (room : stripLength s g C (4000*g.base) (searchCost p.L.H (2*len₀))≤g.G)
    (live : W.coord w window+11*g.G≤(F₀.line t₀).bound)
    (early : path.cost s.δ 0≤(F₀.line t₀).clock s.δ (W.coord w window+9*g.G)+100*s.δ)
    (late : (F₀.line t₀).clock s.δ (W.coord w window+11*g.G)≤path.cost s.δ path.last+100*s.δ)
    (timing : Opportunity.width costs≤book.limit.K)
    (long : 100*book.limit.K≤10*p.L.H)
    (linked : ∀ q, W.coord w window+10*g.G<path.time q →
      path.time q<W.coord w window+11*g.G → q≤path.last → intervals.ready q →
      ∀ a n, a+n≤q → (∀ i, a≤i → i<a+n → path.InBand s.δ p.L.H i q) →
      Opportunity.Linked book path a n)
    (actual : ∀ q, W.coord w window+10*g.G<path.time q →
      path.time q<W.coord w window+11*g.G → q≤path.last →
      ∀ a, intervals.wins a → a.issued q → a.kind = .low →
      ∃ j, path.Witness p.L.R p.L.d j q) :
    ∃ j q post origin,
      Chosen (Bidding.catalog F₀ t₀).book a₀ path book intervals s.δ costs j q post ∧
      InLane (F₀.actual t₀ p₀) W w o₀ window origin (path.time j) ∧
      W.coord w window+10*g.G<path.time q ∧ path.time q<W.coord w window+11*g.G := by
  let A := F₀.actual t₀ p₀
  obtain ⟨h,inside,ample,mark⟩ :=
    search_mid (A:=A) view text room path live early late
  obtain ⟨q,l,r,j,post,pick⟩ := Dispatch.choose (Bidding.catalog F₀ t₀).book a₀ path book
    intervals A.metric ample inside timing long
    (fun q l r => linked q (mark q l r).1 (mark q l r).2.1 (by omega))
    (fun q l r => actual q (mark q l r).1 (mark q l r).2.1 (by omega))
  obtain ⟨lo,hi⟩ := (mark q l r).2.2 j pick.selected.before pick.selected.band
  have present := Nat.le_trans (Nat.le_of_lt pick.selected.before) pick.live
  obtain ⟨origin,lane⟩ := InLane.from_band (A:=A) view text size small width
    (path.atSite _ present) (path.live _ present) (Nat.le_of_lt lo) (Nat.le_of_lt hi)
  exact ⟨j,q,post,origin,pick,lane,(mark q l r).1,(mark q l r).2.1⟩

end
end GSH.Startup
