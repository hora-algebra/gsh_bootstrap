module

public import GSH.Mix.Relative
public import GSH.Mix.AngularDecision

@[expose] public section

/-!
The ordinary angular decision on a physical contact. An arbitrary
unequal-coarse contact may have different fine projections on its two
arms even when the full coarse labels coincide. The two projections are
therefore taken separately from a coarse label.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line.Contact
open GSH.Mix.Carry GSH.Mix.Tiles GSH.Mix.Fine

variable {L G T : Type} {a : Line} {p c F α β δ C : Int}
    {x y fiL fiR : Word} {coL coR : T} {l : L}
    {report : Option (L × L)} {d : Clock} {m : Nat}

variable (u : a.Contact p c F x y α β)
include u

/-- Exactness and backward dispatch on a diagonal in the translated grid.
The provisional tile in the suffix is required to have the claimed extra
position in mode one. -/
theorem exact_at (tr : a.Translates p F)
    (agree : Angular.Matches a.D a.N u.mode (val a.c x a.m) (val a.c y a.m) α β)
    (ext : u.mode=1 → (a.grid u.z).extra=1) :
    Tiles.mode a.P a.grid p=u.mode ∧ a.t p=val a.c x a.m+val a.c y a.m ∧
    a.rem p=α+β ∧ a.s p=c+val a.c y a.m*a.D+β-F := by
  have := a.positive
  have lo : p-a.H≤p := by unfold H;omega
  have hi : p≤p+a.K+5*a.H := by unfold H K;omega
  obtain ⟨_,mm,tm,rm,sm⟩ := a.good.exact a.pos u.arms agree ext
  obtain ⟨tt,rr,ss⟩ := tr.angle lo hi
  have m₁ := mode_move a.P (tr.same p lo hi)
  change a.t (p+F)=_ at tm
  change a.rem (p+F)=_ at rm
  change a.s (p+F)=_ at sm
  exact ⟨m₁.symm.trans mm,tt.symm.trans tm,rr.symm.trans rm,by omega⟩

theorem pilot (tr : a.Translates p F) (sub : d.w m∣a.D) :
    ∃ e k, -1≤e ∧ e≤1 ∧ -4≤k ∧ k≤4 ∧
      a.t p=(val a.c x a.m +val a.c y a.m+Tiles.mode a.P a.grid p-u.mode+k)%a.N ∧
      a.rem p-α=β+e-a.D*k ∧
      Close a.N (a.t p) (val a.c x a.m+val a.c y a.m) 6 ∧
      Close (d.w m) (a.rem p%d.w m) (α+β) 1 := by
  have pp := a.positive
  have bound := u.distance
  have eq := u.placement
  have near := u.near
  have lo : p-a.H≤p := by unfold H;omega
  have hi : p≤p+a.K+5*a.H := by unfold H K;omega
  have : 10000000*a.P≤a.B := a.large
  obtain ⟨e,k,el,eh,kl,kh,te,re,tcl,rcl⟩ :=
    a.good.close_contact a.pos sub
      (by change p+F+a.P<u.z+a.B ∧ u.z+a.P<p+F+a.B;omega) u.arms
  obtain ⟨tt,rr,_⟩ := tr.angle lo hi
  have mm := mode_move a.P (tr.same p lo hi)
  refine ⟨e,k,el,eh,kl,kh,?_⟩
  rw [←tt,←rr,←mm]
  exact ⟨te,re,tcl,rcl⟩

theorem views (tr : a.Translates p F) (pos : 10≤C) (sub : d.w m∣a.D) :
    View a.c d a.m m C (a.digits (a.t p)) (Sectors.digits d m (a.rem p))
      (val a.c x a.m) (val a.c y a.m) α β := by
  obtain ⟨_,_,_,_,_,_,_,_,tcl,rcl⟩ := u.pilot tr sub
  refine ⟨a.canonical _,(Sectors.equation _ _ _).1,?_,?_⟩
  · rw [a.t_val]
    exact tcl.mono (by omega)
  · change Close _ (Sectors.read d m m (a.rem p)) _ _
    rw [(Sectors.equation _ _ _).2]
    exact rcl.mono (by omega)

variable (v : Rules d m C L G) (q : Scan a.c a.m δ T (Part L G))

theorem unequal_coarse (tr : a.Translates p F) (sub : d.w m∣a.D)
    (width : Scan.Space a.c a.m δ (C+5)) (unequal : q.witness coL coR x y)
    (left : (q.fields coL).represents d m α fiL)
    (right : (q.rfields coR).represents d m β fiR)
    (hL : v.leftProof (q.fields coL) fiL)
    (hR : v.rightProof (q.rfields coR) fiR) :
    ¬∃ l, useFine v q (a.digits (a.t p)) (Sectors.digits d m (a.rem p)) report l :=
  coarse_wins v q (u.views tr v.pos sub) width u.left u.right rfl rfl
    unequal left right hL hR

theorem unequal_fine (tr : a.Translates p F) (sub : d.w m∣a.D)
    (width : Scan.Space a.c a.m δ (C+5))
    (bound : Angular.Ordinary a.N (val a.c x a.m+val a.c y a.m))
    (reserved : ¬v.blocked (q.claims (a.digits
      (val a.c x a.m+val a.c y a.m)) δ) l)
    (fl : Signed d fiL m) (fr : Signed d fiR m)
    (xl : Close (d.w m) (val d fiL m) α 0)
    (xr : Close (d.w m) (val d fiR m) β 0)
    (ordinary : report=some (l,l))
    (first : (v.first (v.owner l)).ordered fiL fiR l)
    (second : (v.second (v.owner l)).ordered fiL fiR l) :
    ∀ j, useFine v q (a.digits (a.t p)) (Sectors.digits d m (a.rem p)) report j ↔
      j=l := by
  have yes := fine_wins v q (u.views tr v.pos sub) width (a.canonical _)
    (a.value bound.1 bound.2) reserved fl fr xl xr ordinary first second
  intro j
  exact ⟨fun h => v.signal_unique h.1 yes.1, fun e => e.symm ▸ yes⟩

end GSH.Mix.Mixed.Line.Contact
