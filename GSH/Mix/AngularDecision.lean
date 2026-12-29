module

public import GSH.Mix.Coarse

@[expose] public section

/-!
Priority between equal-coarse and equal-fine contacts. The premises
distinguish the actual angular and fine totals from the nominal total
of a pair with equal coarse tags. There is no exact-total assumption
in either mismatch theorem.
-/

set_option autoImplicit false
namespace GSH.Mix.Fine
open GSH.Mix.Carry

variable {c co : Clock} {m k : Nat} {L G F : Type} {C δ : Int}
  {p z z' cut D a b α β η η₀ j ε : Int}
  {trueCo trueFi : Word}

structure View (co c : Clock) (k m : Nat) (C : Int)
    (trueCo trueFi : Word) (a b α β : Int) : Prop where
  actual : Canonical co trueCo k
  fine : Canonical c trueFi m
  coNear : Close (co.w k) (val co trueCo k) (a+b) (C+5)
  fiNear : Close (c.w m) (val c trueFi m) (α+β) C

theorem view_from_tiles {r : Int}
    (a0 : Canonical co trueCo k) (f0 : Canonical c trueFi m)
    (u : GSH.Mix.Angular.Actual D (co.w k) p z η₀ (val co trueCo k) r)
    (v : GSH.Mix.Angular.Arms D p z' cut η a b α β)
    (tiles : z-z' = (j*co.w k)*D + ε) (lo : -C ≤ ε) (hi : ε ≤ C)
    (sub : c.w m ∣ D) (digit : val c trueFi m = r % c.w m) :
    View co c k m C trueCo trueFi a b α β := by
  obtain ⟨_,_,_,_,coarse,fine⟩ := GSH.Mix.Angular.contact u v tiles lo hi sub
  exact ⟨a0,f0,coarse,digit.symm ▸ fine⟩

variable (v : Rules c m C L G) (q : Scan co k δ F (Part L G))
  {l : L} {u w : F} {coL coR fiL fiR nom : Word} {report : Option (L × L)}

/-- The actual signal branch in §7.7. -/
def useFine (trueCo trueFi : Word) (report : Option (L × L)) (l : L) : Prop :=
  v.signal report trueFi l ∧ ¬v.blocked (q.claims trueCo (δ/3)) l

/-- Distinct coarse tags force angular priority irrespective of the
fine tag identities. This includes coincident full labels. -/
theorem coarse_wins (state : View co c k m C trueCo trueFi a b α β)
    (width : Scan.Space co k δ (C+5))
    (lc : Signed co coL k) (rc : Signed co coR k)
    (al : val co coL k=a) (br : val co coR k=b)
    (unequal : q.witness u w coL coR)
    (fl : (q.fields u).represents c m α fiL)
    (fr : (q.rfields w).represents c m β fiR)
    (ex1 : v.leftProof (q.fields u) fiL)
    (ex2 : v.rightProof (q.rfields w) fiR) :
    ¬∃ l, useFine v q trueCo trueFi report l := by
  rintro ⟨t,yes,no⟩
  have cl := state.coNear
  rw [←al,←br] at cl
  have narrow := q.narrow lc rc state.actual cl width unequal
  have ban := v.detected fl fr ex1 ex2 state.fine state.fiNear yes.2
  exact no ⟨(q.fields u,q.rfields w),narrow,ban⟩

/-- Distinct fine tags attached to one common active coarse tag.
The two ordered-layer conditions are the designated (0,1) positions.
The common-label report is the ordinary signed-report output from §2.
Only the nominal coarse sum is used for the wide-list reservation. -/
theorem fine_wins (state : View co c k m C trueCo trueFi a b α β)
    (width : Scan.Space co k δ (C+5))
    (nominal : Canonical co nom k) (nominalValue : val co nom k = a+b)
    (reserved : ¬v.blocked (q.claims nom δ) l)
    (fl : Signed c fiL m) (fr : Signed c fiR m)
    (xl : Close (c.w m) (val c fiL m) α 0)
    (xr : Close (c.w m) (val c fiR m) β 0)
    (ordinaryReport : report=some (l,l))
    (first : (v.first (v.owner l)).ordered fiL fiR l)
    (second : (v.second (v.owner l)).ordered fiL fiR l) :
    useFine v q trueCo trueFi report l := by
  have fine : Close (c.w m) (val c trueFi m)
      (val c fiL m+val c fiR m) C := by
    simpa using state.fiNear.trans (xl.add xr).symm
  refine ⟨v.same_label ordinaryReport fl fr state.fine fine first second,?_⟩
  rintro ⟨s,seen,ban⟩
  have cl := state.coNear
  rw [←nominalValue] at cl
  exact reserved ⟨s,q.inclusion state.actual nominal cl width s seen,ban⟩

/-- Cardinalities at the sizes actually used in the construction. -/
theorem choose_label {K : Nat}
    (valid : ∀ a, (q.rfields a).valid v.owner)
    (self : G → Prop) (selfSmall : Small self 1)
    (extra : L → Prop) (extraSmall : Small extra K)
    (groups : List G) (nd : groups.Nodup) (length : groups.length=2*q.budget+3)
    (copies : G → List L)
    (good : ∀ g, g ∈ groups → (copies g).Nodup ∧
        10*q.budget+K+10 ≤ (copies g).length ∧ ∀ l, l ∈ copies g → v.owner l=g) :
    ∃ g l, g ∈ groups ∧ l ∈ copies g ∧ v.owner l=g ∧
      ¬self g ∧ ¬extra l ∧ ¬v.blocked (q.claims trueCo δ) l := by
  apply v.available (q.claimsFew trueCo) _ self selfSmall extra extraSmall groups nd
    (by omega) copies
  · intro g hg
    obtain ⟨h1,h2,h3⟩ := good g hg
    exact ⟨h1,by omega,h3⟩
  · rintro s ⟨pair,_,eq⟩
    rw [←eq]
    exact valid pair.2
end GSH.Mix.Fine

