import Shogi.Formations.ForwardMoves

/-!
At least five files must fill completely if the defender is immobile.
One file may be disturbed by the enemy move. Each additional exceptional
file needs a bishop or knight from the stock left after the reservations.
Counting the six home pieces gives a contradiction to the total stock.
-/

namespace Shogi.Formations

theorem no_additions {p q : Position} {m : Move} (move : play? p m = some q)
    {x : Square} {r : Piece} (cell : q.board.get x = some r) (them : r.side = p.turn.other) :
    p.board.get x = some r := by
  have diff : p.turn ≠ r.side := by rw [them]; cases p.turn <;> decide
  cases m with
  | slide a d up =>
    simp only [play?, slide?] at move
    cases src : p.board.get a with
    | none => simp [src] at move
    | some man =>
      simp only [src] at move
      obtain ⟨valid, move⟩ := Option.ite_none_right_eq_some.mp move
      simp only [Bool.and_eq_true, beq_iff_eq] at valid
      have who := valid.1.1.1.1
      injection move with hq
      subst q
      change ((p.board.set a.val none a.isLt).set d.val _ d.isLt)[x.val] = some r at cell
      simp only [Vector.getElem_set] at cell
      split at cell
      · have := Option.some.inj cell
        subst r
        exact False.elim (diff who.symm)
      split at cell
      · contradiction
      exact cell
  | drop k d =>
    simp only [play?, drop?] at move
    split at move
    · injection move with hq
      subst q
      change (p.board.set d.val _ d.isLt)[x.val] = some r at cell
      simp only [Vector.getElem_set] at cell
      split at cell
      · have := Option.some.inj cell
        subst r
        exact False.elim (diff rfl)
      exact cell
    · contradiction

def pathOK (plan : Plan) : List Square → Bool
  | a :: b :: xs => movable plan a && ahead plan.side a b && pathOK plan (b :: xs)
  | _ => true

def reaches (l : List Square) (b : Board) (s : Side) : Prop :=
  ∀ x, l.head? = some x → friend b s x = true

theorem fill_path {plan : Plan} {b : Board} {l : List Square}
    (forced : ∀ a d, movable plan a = true → ahead plan.side a d = true →
       friend b plan.side a = true → exception b plan.side a = false →
       friend b plan.side d = true)
    (path : pathOK plan l = true) (start : reaches l b plan.side)
    (walk : ∀ x ∈ l, exception b plan.side x = false) :
    ∀ x ∈ l, friend b plan.side x = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have first := start a rfl
    intro x hx
    rcases List.mem_cons.mp hx with eq | later
    · exact eq ▸ first
    cases l with
    | nil => contradiction
    | cons d rest =>
      simp [pathOK] at path
      refine ih path.2 ?_ (fun y hy => walk y (.tail _ hy)) x later
      intro y loc
      simp at loc
      subst y
      exact forced a d path.1.1 path.1.2 first (walk a (by simp))

/-- Each file has seven squares. Charge a missing file to the landing
    square or to an exceptional piece in that file before the attack. -/
theorem path_count {plan : Plan} {p q : Position} {m : Move} {l : List Square}
    (forced : ∀ a d, movable plan a = true → ahead plan.side a d = true →
       friend q.board plan.side a = true → exception q.board plan.side a = false →
       friend q.board plan.side d = true)
    (path : pathOK plan l = true) (n : l.length = 7)
    (first : reaches l p.board plan.side)
    (turn : p.turn.other = plan.side) (move : play? p m = some q) :
    7 ≤ l.countP (friend q.board plan.side) +
      7 * l.countP (exception p.board plan.side) + 7 * l.countP (· == landing m) := by
  by_cases lost : l.countP (· == landing m) = 0
  case neg => omega
  by_cases bad : l.countP (exception p.board plan.side) = 0
  case neg => omega
  have clean : ∀ x ∈ l, exception q.board plan.side x = false := by
    intro x hx
    apply Bool.eq_false_iff.mpr
    intro blocked
    simp [exception, Option.any_eq_true] at blocked
    obtain ⟨r,cell,side,kind⟩ := blocked
    have before := no_additions move cell (side.trans turn.symm)
    have none := List.countP_eq_zero.mp bad x hx
    simp [exception, before,side,kind] at none
  have seed : reaches l q.board plan.side := by
    intro x head
    have here : x ∈ l := by obtain ⟨rest,eq⟩ := List.head?_eq_some_iff.mp head; simp [eq]
    have intact := List.countP_eq_zero.mp lost x here
    have prior := first x head
    simp [friend,Option.any_eq_true] at prior ⊢
    obtain ⟨r,cell,side⟩ := prior
    exact ⟨r,(preserves move).2.2.2 x r cell (side.trans turn.symm)
         (.inl (by simpa using intact)),side⟩
  have full := List.countP_eq_length.mpr (fill_path forced path seed clean)
  omega

theorem add_paths {plan : Plan} {p q : Position} {m : Move} {files : List (List Square)}
    (forced : ∀ a d, movable plan a = true → ahead plan.side a d = true →
       friend q.board plan.side a = true → exception q.board plan.side a = false →
       friend q.board plan.side d = true)
    (clear : ∀ l ∈ files, pathOK plan l = true ∧ l.length = 7)
    (first : ∀ l ∈ files, reaches l p.board plan.side)
    (turn : p.turn.other = plan.side) (move : play? p m = some q) :
    files.length * 7 ≤ files.flatten.countP (friend q.board plan.side) +
      7 * files.flatten.countP (exception p.board plan.side) +
      7 * files.flatten.countP (· == landing m) := by
  induction files with
  | nil => simp
  | cons l ls ih =>
    have localCount := path_count forced (clear l (by simp)).1 (clear l (by simp)).2
      (first l (by simp)) turn move
    specialize ih (fun x hx => clear x (.tail _ hx)) (fun x hx => first x (.tail _ hx))
    simp only [List.length_cons, List.flatten_cons, List.countP_append]
    omega

def special (b : Board) (x : Square) : Bool :=
  (b.get x).any fun p => p.kind == .knight || p.kind == .bishop

def occupied (b : Board) (x : Square) : Bool := (b.get x).isSome

/-- The crown contains the king and its five neighbors. The columns
    begin at the pawns. Reserved knights and bishops lie outside those files. -/
structure Files where
  crown : List Square
  columns : List (List Square)
  reserved : List Square

def Files.geometry (f : Files) (plan : Plan) : Prop :=
  (f.crown ++ f.columns.flatten).Nodup ∧ (f.reserved ++ f.columns.flatten).Nodup ∧
    f.crown.length = 6 ∧ f.columns.length + f.reserved.length = 12 ∧
    (f.crown.all fun x => plan.ring.contains x) = true ∧
    (f.columns.all fun l => pathOK plan l && l.length == 7) = true

def Files.filled (f : Files) (b : Board) (s : Side) : Prop :=
  (∀ x ∈ f.reserved, special b x = true ∧ friend b s x = true) ∧
  ∀ l ∈ f.columns, reaches l b s

/-- Only two upper bounds on the stock are needed. -/
def stock (b : Board) : Prop :=
  squares.countP (occupied b) ≤ 40 ∧ squares.countP (special b) ≤ 6

theorem count_control {A B : List Square} {u v : Square → Bool}
    (unique : A.Nodup) (includeAll : ∀ x ∈ A, u x = true → x ∈ B ∧ v x = true) :
    A.countP u ≤ B.countP v := by
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply (unique.sublist List.filter_sublist).length_le_of_subset
  intro x hx
  rw [List.mem_filter] at hx ⊢
  exact includeAll x hx.1 hx.2

/-- Every enemy move admits a board reply, including a quiet move or drop. -/
theorem Files.reply {plan : Plan} {p q : Position} {m : Move} {f : Files}
    (valid : plan.valid = true) (covered : plan.present p.board)
    (geometry : f.geometry plan) (pieces : f.filled p.board plan.side)
    (material : stock p.board) (turn : p.turn.other = plan.side)
    (move : play? p m = some q) (normal : ordinaryKings q.board) :
    ∃ x y up, (play? q (.slide x y up)).isSome = true := by
  rcases Plan.intact_or_recapture valid covered turn move normal with ⟨ring,king⟩ | ⟨r,_,wins⟩
  case inr => exact ⟨r.src,r.dst,false,wins⟩
  obtain ⟨unique,different,six,total,inside,clear⟩ := geometry
  obtain ⟨reserved,first⟩ := pieces
  obtain ⟨size,supply⟩ := material
  apply Classical.byContradiction
  intro stuck
  simp only [not_exists, Bool.not_eq_true] at stuck
  obtain ⟨next,enemy,_,_⟩ := preserves move
  have active : plan.side = q.turn := turn.symm.trans next.symm
  rw [←Side.other_other p.turn,←next] at enemy
  have forced := fun a d => @must_fill plan q a d active valid ring king normal enemy
  simp only [List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at clear
  have lanes := add_paths (fun a d spot step own walks => forced a d spot step own walks stuck)
    clear first turn move
  have back : f.crown.countP (friend q.board plan.side) = 6 := by
    rw [←six,List.countP_eq_length]
    intro x hx
    have hit := List.all_eq_true.mp inside x hx
    obtain ⟨r,cell,side⟩ := ring x (by simpa using hit)
    simp [friend,cell,side]
  have marked : f.reserved.countP (special p.board) = f.reserved.length :=
    List.countP_eq_length.mpr (fun x hx => (reserved x hx).1)
  have overall : (f.crown ++ f.columns.flatten).countP (friend q.board plan.side) ≤
      squares.countP (occupied p.board) := by
    apply count_control unique
    intro x _ ally
    simp [friend,Option.any_eq_true] at ally
    obtain ⟨r,here,same⟩ := ally
    have before := no_additions move here (same.trans turn.symm)
    simp [squares,occupied,before]
  have uncommon : (f.reserved ++ f.columns.flatten).countP (special p.board) ≤
      squares.countP (special p.board) := by
    exact count_control different (by simp [squares])
  have scarce : f.columns.flatten.countP (exception p.board plan.side) ≤
      f.columns.flatten.countP (special p.board) := by
    have nodup := unique.sublist (List.sublist_append_right f.crown f.columns.flatten)
    apply count_control nodup
    intro x hx rare
    simp [exception,Option.any_eq_true,still] at rare
    obtain ⟨r,cell,_,_,kind⟩ := rare
    exact ⟨hx,by simpa [special,cell] using kind⟩
  have single : f.columns.flatten.countP (· == landing m) ≤ 1 := by
    have nodup := unique.sublist (List.sublist_append_right f.crown f.columns.flatten)
    have temp := count_control (B := [landing m]) (u := (· == landing m)) (v := fun _ => true)
      nodup (by simp)
    simpa using temp
  rw [List.countP_append] at overall uncommon
  omega

end Shogi.Formations
