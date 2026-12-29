module

public import GSH.Mixed.Geom.NearWitness

@[expose] public section

/-! The first and, if present, second actual groups in a high
meeting. They have a common projected gap even when the first
panel has zero width. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b c : Nat} {B Q : Group α} {q : List (Group α)}
  {P : Pins K}

theorem Group.Chain.head (h : Group.Chain K w B q)
    (text : t=K.project w T y)
    (enter : (K.next w .first l).out≤B.first R)
    (close : Group.Close K w B (K.next w .first l))
    (tail : Group.Tail P w (Group.terminal B q))
    (pos : K.runs w=l++Group.runs B q++r) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.run=B.run ∧
      Group.Trace K w B U.prior (Join.contact K w l (B.first R)) U.start := by
  rw [List.append_assoc] at pos
  change K.runs w=l++B.run::(q.map Group.run++r) at pos
  obtain ⟨U,atU,e⟩ := Panel.at_list text pos
  have act : U.Actual y := ⟨_,_,atU⟩
  have first : Group.Tail P w B := by
    cases h with
    | final => exact tail
    | cons meet _ _ many _ => exact Or.inr ⟨_,meet,many⟩
  exact ⟨U,act,e,Group.trace_head h.good h.small enter close first pos act e⟩

theorem HighJoin.head (z : HighJoin K w l r B q a b)
    (text : t=K.project w T y)
    (left : PriorShape P w a) (right : RightTest P w b)
    (safe : Unchanged R r b) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.run=B.run ∧
      Group.Trace K w B U.prior (K.coord w b) U.start := by
  have pos := z.order
  rw [List.append_assoc] at pos
  have close := z.list.good.near z.chain.small (P:=P)
    (by rw [z.first];exact left) (r:=q.map Group.run++r) pos
  have tail : Group.Tail P w (Group.terminal B q) :=
    Or.inl (by rw [Group.terminal_last,z.last];exact right)
  rw [z.seam safe,←z.first]
  exact z.chain.head text z.enter close tail z.order

theorem HighJoin.second (z : HighJoin K w l r B (Q::q) a b)
    (text : t=K.project w T y)
    (right : RightTest P w b) (safe : Unchanged R r b) :
    ∃ U : Panel K w T t, U.Actual y ∧ U.run=Q.run ∧
      Group.Trace K w Q U.prior (K.coord w b) U.start := by
  have pos : K.runs w=(l++[B.run])++Group.runs Q q++r := by
    simpa only [Group.runs,List.map_cons,List.append_assoc,List.singleton_append] using z.order
  have tail : Group.Tail P w (Group.terminal Q q) :=
    Or.inl (by rw [Group.terminal_last];rw [show Group.endAt R Q q=b from z.last];exact right)
  cases z.chain with
  | cons m small free many h =>
    have early := m.next many (by unfold Group.Small at small;have := K.scales;omega)
      z.enter free z.step
    have pass : (K.next w .first (l++[B.run])).out≤Q.first R := by
      rw [Control.next_append];exact early
    rw [z.seam safe,←z.first,←m.transport small z.enter]
    exact h.head text pass (m.close P h.small _) tail pos

end
end GSH.Mixed.Geom
