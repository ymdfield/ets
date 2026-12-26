# ETS の全体設計

**ETS の全体設計は、Indexed Container による帰納的構造の一般化、Reduction Semantics による動的意味論、`typingJudgment` による静的意味論と動的意味論の接続、それらからのメタ理論の定義、という四つの部分で構成します。**

IC の適用対象は構文規則・静的推論規則・終了形の規則の三つです。合成方法は基盤言語側が定義します。

# 1. 全体構成

```text
ExtensibleTypeSystem
│
├── Core
│   ├── IndexedContainer
│   │   ├── IC
│   │   ├── Tree
│   │   └── Derives
│   │
│   ├── ReductionSemantics
│   │   ├── Ctx
│   │   ├── plug
│   │   ├── Dynamics
│   │   ├── Final
│   │   ├── Step
│   │   ├── Steps
│   │   └── CanProgress
│   │
│   ├── Language
│   │   ├── Language
│   │   └── OK
│   │
│   └── Safety
│       ├── ProgressAt
│       ├── PreservationAt
│       ├── SoundnessAt
│       ├── Progress
│       ├── Preservation
│       └── Soundness
│
├── Libraries
│   ├── Container
│   ├── Binding
│   ├── Scoped
│   ├── Visibility
│   ├── TwoLevel
│   ├── Mode
│   └── Composition
│
└── Commands
```

各層の責務は次の通りです。

| 層 | 責務 |
|---|---|
| Core | 一般的な数学的定義と、体系に依存しない定理 |
| Libraries | 関手の合成、束縛、代入などの再利用可能な構成手段 |
| Commands | 言語の表示、定理の型と公理依存の照合 |
| 基盤言語 | 拡張をパラメータとする具体的な言語の定義 |
| API | 拡張パラメータとして渡す追加定義 |
| 利用者 | API の選択・合成・各種性質の証明 |

言語、API、合成関数、定理は通常の Lean の宣言です。記法は式の一部に付けます。例えば `R ⊕ᵢ S` は `IC.sum R S` を表し、片方だけを任意の Lean 式に置き換えることもできます。検査コマンドは定義済みの言語と定理を読み取ります。

# 2. Indexed Container

## 2.1 IC

```lean
structure IC (I : Type) where
  Shape : I → Type
  Pos : {i : I} → Shape i → Type
  next : {i : I} → (s : Shape i) → Pos s → I
```

数学的には、このデータが次の自己関手を表現します。

```text
F : (I → Type) → (I → Type)

F(X)(i) = Σ s : Shape(i),
            Π p : Pos(s), X(next(s,p))
```

| フィールド | 意味 |
|---|---|
| `I` | 添字の型 |
| `Shape i` | 添字 `i` を持つ一段の構造 |
| `Pos s` | 再帰的な子の位置 |
| `next s p` | その位置の子に要求される添字 |

## 2.2 Tree

構文などの帰納的データ型を構築します。

```lean
inductive Tree {I : Type}
    (R : IC I) : I → Type where

  | node {i}
      (s : R.Shape i)
      (child : ∀ p : R.Pos s,
        Tree R (R.next s p)) :
      Tree R i
```

数学的には、

```text
Tree R = μX. Fᵣ(X)
```

です。

## 2.3 Derives

推論規則から帰納的述語を構築します。

```lean
inductive Derives {I : Type}
    (R : IC I) : I → Prop where

  | apply {i}
      (s : R.Shape i)
      (prem : ∀ p : R.Pos s,
        Derives R (R.next s p)) :
      Derives R i
```

対応する述語上の作用素は、

```text
Φᵣ(P)(i) =
  ∃ s : Shape(i),
    ∀ p : Pos(s), P(next(s,p))
```

です。

`Derives R` はこの作用素の最小不動点です。

## 2.4 IC の使用箇所

| | 構文論 | 静的意味論 | 終了形 |
|---|---|---|---|
| 添字 | `Index` | `Judgment` | `Sigma Config` |
| Shape | 構文構成子 | 推論規則 | 終了形の規則 |
| Pos | 部分構文の位置 | 前提の位置 | 前提の位置 |
| next | 部分構文の添字 | 前提判断 | 前提となる終了形判断 |
| 解釈 | `Tree` | `Derives` | `Derives` |
| 結果 | `Type` | `Prop` | `Prop` |

この三つに同じ IC の定義を使用します。

# 3. 構文論

構文には **Intrinsically scoped syntax** を採用します。

基盤言語が構文カテゴリーとスコープを表す添字を定義します。

System F の型には型変数の数 `n`、項には型変数と項変数の数 `n, m` を添字として与えます。`Binding.Signature` を選んだ基盤では、変数をスコープから取り出し、それ以外の構成子を署名で指定します。`ops ⊕ₛ E` は基盤と拡張の署名の直和です。

```lean
abbrev Syntax := Signature (TwoLevel.scopes Unit)
abbrev Ty (E : Syntax) (n : Nat) := TwoLevel.Ty (ops ⊕ₛ E) (fun _ => n)
abbrev Tm (E : Syntax) (n m : Nat) := TwoLevel.Tm (ops ⊕ₛ E) (fun _ => n) m
```

`Signature.container` が一段の構文を表す IC を与え、`Signature.Term` がその `Tree` を取ります。変数の部分を明記すると、始代数は次の形です。

```text
Term(E) = μX. Var ⊕ (BaseOps(X) ⊕ E(X))
```

型付けは構文木の添字には含めず、独立した静的意味論として定義します。

## 3.1 Binding ライブラリ

`Binding.Scopes` は各カテゴリーのスコープと変数、子位置から子のカテゴリーとスコープを求める関数を指定します。`Signature.Action` は変数の像と子位置への環境の移送を指定します。恒等則・合成則は変数と環境の移送に対する条件から、木の構造帰納法で従います。

`TwoLevel` は型と項について、`Visibility` は参照可能な変数種を関係で与えた任意のカテゴリーについて、名前変更と同時代入の六法則を提供します。子位置で複数の変数を束縛する場合にも、既存の変数の番号は変えずに新しい変数を末尾に追加します。

個々の型体系について成立する型付けの代入補題は、基盤言語側の証明対象です。

# 4. 静的意味論

## 4.1 Judgment

基盤言語が静的判断のデータ型を定義します。

例えば STLC なら、

```lean
inductive Judgment (E : Syntax) where
  | has {m : Nat} (Γ : Env E m) (e : Tm E m) (A : Ty E)
```

です。

複数の判断を持つ体系では、同じ `Judgment` に型付け判断、kind 判断などを含めることができます。

`Judgment` の値は、成立・不成立がまだ決まっていない判断を表します。

## 4.2 StaticRules

```lean
staticRules : IC Judgment
```

この IC が、静的推論規則の一段を表現します。

例えば、

```text
Γ ⊢ f : A → B     Γ ⊢ x : A
─────────────────────────────
       Γ ⊢ f x : B
```

という規則は、

```text
Shape j    = 規則の引数と、結論が j に等しいことの証拠
Pos        = Fin 2
next 0     = Γ ⊢ f : A → B
next 1     = Γ ⊢ x : A
```

として表現されます。`IC.collect typing` は各規則の引数を選び、`typing` は `[Γ ⊢ f ∶ A ⇒ₜ B, Γ ⊢ x ∶ A] ─── Γ ⊢ f ·ₐ x ∶ B` のような式で前提と結論を指定します。

## 4.3 導出可能性

ETS が提供する `Derives` を使用します。

```lean
Static := Derives staticRules
```

例えば、

```lean
Derives staticRules (.has Γ e a)
```

が、

```text
Γ ⊢ e : A
```

の成立を表します。

静的推論規則の拡張についても、構文と同様に、基盤言語が一段の規則を合成してから `Derives` を適用します。

# 5. 動的意味論

動的意味論には Reduction Semantics を採用します。

基盤言語は次の構造を与えます。

```lean
structure Dynamics where
  Mode : Type

  Config : Mode → Type

  Frame : Mode → Mode → Type

  fill :
    ∀ {i j}, Frame i j → Config i → Config j

  finalRules : IC (Sigma Config)

  root :
    ∀ i, Config i → Config i → Prop
```

## 5.1 Mode と Config

```lean
Mode : Type
Config : Mode → Type
```

- `Mode` は評価判断の種類です。
- `Config i` は評価判断 `i` が扱う構成の型です。

基盤言語は、評価判断ごとに異なる構成を指定できます。

## 5.2 Frame と fill

```lean
Frame : Mode → Mode → Type
```

`Frame i j` は、穴の評価判断が `i`、全体の評価判断が `j` である一段の評価文脈です。

```lean
fill :
  ∀ {i j}, Frame i j → Config i → Config j
```

`fill` は構成全体を受け取り、外側の構成を構築します。

例えば、型抽象の内部を評価する場合、

```lean
tabs :
  Frame (.eval (n+1) m) (.eval n m)
```

というフレームを定義できます。

フレーム自体の構成方法は基盤言語に属します。

## 5.3 Ctx

ETS は一段のフレームから、任意の深さの評価文脈を構築します。

```lean
inductive Ctx
    (Frame : M → M → Type) :
    M → M → Type where

  | hole {i} :
      Ctx Frame i i

  | wrap {i j k} :
      Frame j k →
      Ctx Frame i j →
      Ctx Frame i k
```

評価文脈の穴埋め操作は次の再帰式で定義します。

```text
plug hole c       = c
plug (wrap f E) c = fill f (plug E c)
```

`Ctx` が直接受け取るのは `Frame` です。`Dynamics` 全体を要求しないため、言語側が根規則を定義する際にも評価文脈を参照できます。

## 5.4 Final

```lean
finalRules : IC (Sigma Config)
```

`Sigma Config` は、

```text
Σ i : Mode, Config i
```

です。

ETS はこれを添字とする帰納的述語を構築します。

```lean
def Final (i : D.Mode)
    (c : D.Config i) : Prop :=
  Derives D.finalRules ⟨i, c⟩
```

これによって、再帰的かつ拡張可能な終了形の定義を提供します。

## 5.5 Root

```lean
root :
  ∀ i, Config i → Config i → Prop
```

根規則は基盤言語が与える関係です。

`root` 自身の再帰的な拡張機構を ETS が提供する必要はないため、IC は使用しません。

根規則が終了形や評価文脈を参照する方法、根規則同士の合成方法は基盤言語が決定します。

## 5.6 Step

ETS が根規則の評価文脈閉包を定義します。

```lean
inductive Step :
    ∀ i, D.Config i → D.Config i → Prop where

  | root {i c d} :
      D.root i c d →
      Step i c d

  | under {i j c d}
      (f : D.Frame i j) :
      Step i c d →
      Step j (D.fill f c) (D.fill f d)
```

数学的には、

```text
  Rootᵢ(c,d)
─────────────
  Stepᵢ(c,d)


       Stepᵢ(c,d)
─────────────────────────
 Stepⱼ(fill f c, fill f d)
```

です。

ETS はこの定義から、標準的な Reduction Semantics との対応を証明できます。

```text
Stepⱼ(c,d)
  ⇔
∃ i E x y,
  Rootᵢ(x,y) ∧
  c = plug E x ∧
  d = plug E y
```

## 5.7 Steps

有限回の遷移は、`Step` の反射推移閉包です。

```lean
inductive Steps (i : D.Mode) :
    D.Config i → D.Config i → Prop where

  | refl {c} :
      Steps i c c

  | cons {c d e} :
      D.Step i c d →
      Steps i d e →
      Steps i c e
```

## 5.8 CanProgress

```lean
def CanProgress (i : D.Mode)
    (c : D.Config i) : Prop :=
  D.Final i c ∨ ∃ d, D.Step i c d
```

終了形であるか、次の一歩が存在することを表します。

この定義では、終了形と簡約可能性の排他性を要求していません。

# 6. Language

`Language` は静的意味論と動的意味論を接続します。

```lean
structure Language where

  Judgment : Type
  staticRules : IC Judgment

  dyn : Dynamics

  Spec : dyn.Mode → Type

  typingJudgment :
    ∀ i, dyn.Config i → Spec i → Judgment

  start : dyn.Mode
```

## 6.1 Spec

`Spec i` は、評価判断 `i` の遷移前後で保存する情報の型です。

例えば、

```text
Γ ⊢ e : A
```

という型付け判断に対して、`Γ` と `A` を保存するなら、

```lean
Spec n := Env n × Ty
```

です。

## 6.2 typingJudgment

```lean
typingJudgment :
  ∀ i, Config i → Spec i → Judgment
```

構成と保存対象から、それらに対応する静的判断を指定します。

例えば、

```lean
typingJudgment n e (Γ, a) :=
  .has Γ e a
```

です。

## 6.3 OK

ETS が型付けの成立を定義します。

```lean
def OK (L : Language)
    (i : L.dyn.Mode)
    (c : L.dyn.Config i)
    (a : L.Spec i) : Prop :=
  Derives L.staticRules
    (L.typingJudgment i c a)
```

これによって、静的意味論とメタ理論が直接接続されます。

```text
Config i × Spec i
        │
        │ typingJudgment
        ▼
     Judgment
        │
        │ Derives staticRules
        ▼
       Prop
```

## 6.4 start

```lean
start : dyn.Mode
```

`start` は、言語全体の進行性と健全性を要求する評価判断です。

基盤言語がこの情報を指定します。

# 7. メタ理論

ETS は以下の命題を全言語共通で定義します。

## 7.1 評価判断ごとの命題

### ProgressAt

```lean
def ProgressAt (i : L.dyn.Mode) : Prop :=
  ∀ c a,
    OK L i c a →
    L.dyn.CanProgress i c
```

### PreservationAt

```lean
def PreservationAt (i : L.dyn.Mode) : Prop :=
  ∀ c d a,
    OK L i c a →
    L.dyn.Step i c d →
    OK L i d a
```

### SoundnessAt

```lean
def SoundnessAt (i : L.dyn.Mode) : Prop :=
  ∀ c d a,
    OK L i c a →
    L.dyn.Steps i c d →
    OK L i d a ∧ L.dyn.CanProgress i d
```

## 7.2 言語全体の命題

```lean
def Progress (L : Language) : Prop :=
  ProgressAt L L.start
```

```lean
def Preservation (L : Language) : Prop :=
  ∀ i, PreservationAt L i
```

```lean
def Soundness (L : Language) : Prop :=
  SoundnessAt L L.start
```

| 命題 | 量化範囲 |
|---|---|
| `Progress` | 開始判断 |
| `Preservation` | 全評価判断 |
| `Soundness` | 開始判断における全ての型付けされた構成と、その有限回の遷移 |

## 7.3 ETS が提供する一般定理

```lean
theorem soundness_iff (i : L.dyn.Mode) :
    SoundnessAt L i ↔
      ProgressAt L i ∧ PreservationAt L i
```

```lean
theorem soundness_of
    (prog : Progress L)
    (pres : Preservation L) :
    Soundness L
```

評価判断を固定した場合、健全性と進行性・型保存の連言は同値です。

言語全体については、`Preservation` が全評価判断を対象とするため、後者の定理は一方向の含意になります。

# 8. 基盤言語と API の構成

```text
基盤言語
├── Index
├── Extension
├── 基盤固有の一段の構文
├── 拡張を受け取る構文関手
├── Syntax
├── Judgment
├── 基盤固有の静的推論規則
├── 拡張を受け取る静的規則関手
├── Mode
├── Config
├── Frame
├── fill
├── 終了形の規則関手
├── root
├── Spec
├── typingJudgment
├── start
└── language : Extension → ETS.Language
```

基盤言語が、拡張パラメータ `E` に対して具体的な定義を構成します。

数学的には、再帰的な拡張対象について、

```text
Syntax(E) = μX. BaseSyntax(X) ⊕ ExtSyntax(E,X)

Static(E) = μP. BaseStatic(E,P) ∪ ExtStatic(E,P)

Final(E)  = μP. BaseFinal(E,P) ∪ ExtFinal(E,P)
```

という構造になります。静的規則や終了形の規則は、拡張後の構文を参照するため、基盤部分も `E` に依存します。

System F では `E` が追加する構文署名、`extra : Component E` がその構文に対する意味論です。基盤は次の合成関数を提供します。

```lean
def assemble (E : Syntax) (extra : Component E) : Language :=
  (host E ⊕ₗ extra).language (T := fun _ => Ty E 0) () (fun _ => Judgment.has Fin.elim0)
```

`Fragment.sum` は一段の規則を合成します。`Fragment.language` は合成後の静的導出を終了形の規則に渡し、それらの導出もフレームと根規則に渡します。根規則は合成後のフレームを参照します。`Fragment.embed` で評価判断を移す場合、`Segments` が表す評価文脈は途中で別の成分の判断を経由しても構いません。

固定環境 `g : G` を受け取る場合、基盤が環境と追加宣言を合成し、言語族 `L : G → Language` と前提 `wf good : G → Prop` を定めます。`Guarantees.preservationGoal` は `∀ g, wf g → Preservation (L g)`、`progressGoal` と `soundnessGoal` はさらに `good g` を要求します。前提の選択と、前提を満たす環境の存在は検証の対象です。

# 9. ETS が保証することの範囲

| 定義 | 決定主体 |
|---|---|
| `IC`・`Tree`・`Derives` | ETS |
| `Ctx`・`plug` | ETS |
| `Step`・`Steps` | ETS |
| `OK` | ETS |
| `Progress`・`Preservation`・`Soundness` | ETS |
| 基盤固有の構文・推論規則 | 基盤言語 |
| 拡張の受け入れ方 | 基盤言語 |
| `Spec`・`typingJudgment`・`start` | 基盤言語 |
| 追加する構文・推論規則 | API |
| API の組合せ | 利用者 |
| 各命題の証明方法 | 基盤言語・利用者 |

この責務分担により、固定された基盤言語について、

```lean
ETS.Soundness (Languages.SystemF.assemble E extra)
```

という証明対象が一意に定まります。

なお、基盤言語の作者が意図した数学的定義を正しく記述しているかは、人間による検証対象です。例えば `typingJudgment` が意図した判断を選択しているかどうかは、その型だけからは保証されません。

また、拡張による既存項の振る舞いの保存、決定性、終了性、文脈同値性の保存などは、それぞれ独立した命題として扱います。

# 10. 検証状況

Lean 4.37.1 でのコアの一般定理の公理依存は次の通りです。

```text
'ETS.Dynamics.step_iff' does not depend on any axioms
'ETS.soundness_iff' does not depend on any axioms
'ETS.soundness_of' does not depend on any axioms
```

| 定理 | 内容 |
|---|---|
| `Dynamics.step_iff` | フレームによる帰納的閉包と評価文脈による簡約の同値性 |
| `soundness_iff` | 評価判断ごとの健全性と進行性・型保存の連言の同値性 |
| `soundness_of` | 言語全体の進行性と型保存から健全性を導出 |

STLC と System F は追加成分に対する条件から進行性と型保存を導き、拡張のない場合の健全性を証明しています。カウンターでは追加する遷移の条件を使った合成と、型保存が成立しない拡張の両方を扱います。[モジュール案内](../../ARCHITECTURE.md) から各定義と証明を参照できます。

[System FC](system-fc.md) の三構成は、基盤の `Base`、ST・STRef を加えた `WithST`、さらに限定継続を加えた `Full` です。前提付きの進行性・型保存・健全性について、Lean の証明があるのは `Base` です。
