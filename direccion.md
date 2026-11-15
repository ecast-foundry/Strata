# Columnar G-Sets — Formalización en Lean 4

Formalización en Lean 4 + Mathlib del artículo **`CG-Sets.tex`**
(*Orbits of Columnar G-Sets: Canonical Forms, Burnside Enumeration, and the JAM Case Study*, Castillo).

---

## 1. Estructura del proyecto

El refactor hizo que el proyecto refleje la jerarquía del artículo:
**columnar G-sets** como objeto primario, **JAM** como instancia concreta.

```
ColumnarGSets/
  Core/
    Chain.lean        Chain A r k (A, r, k libres, sin OptionType)
    Action.lean       MulAction (P x K) (Chain A r k) (P, K libres)
    Order.lean        chainLexLe computable (composicion de piLexLe)
  Orbits/
    Columns.lean      Chain.column, Chain.cols (sobre Fin r, no Fin 3)
    Equivalence.lean  OrbitEquiv (P, K libres)
  Canonical/
    Computable.lean   kappaComputable con foldr
  Instances/
    JAM/
      Instances.lean    JAMK = Bool, LinearOrder (Token Unit), allElems (12 elementos)
      ClosedForms.lean  Verificacion numerica S_PL n
```

## 2. Decisiones de diseño

### 2.1. `JAMK = Bool` (en lugar de `Multiplicative (ZMod 2)`)

`ZMod 2` arrastra la instancia `Field` (`noncomputable`), que bloquea `native_decide`
y `decide`. `Bool` con `Bool.xor` es nativo, decidible, y no requiere `Classical`.
La estructura de grupo es isomorfa a `ZMod 2`.

### 2.2. `Z2.plSmul` trivial (PL vs BU)

El artículo distingue **PL** (planar) de **BU** (buckled) por la acción de `K`
sobre tokens:

- **PL**: `K` solo flipea índices de fila. **Identidad sobre tokens.**
- **BU**: `K` flipea filas **y** sign-flipea tokens.

El módulo actual implementa la acción **PL** (identidad sobre tokens). El sign flip
es específico de BU y requiere una instancia alternativa. Esto es crítico: si se
aplica sign flip a cadenas PL, las cadenas salen del alfabeto `{+0, +j}` (aparecen
`-j`), y los conteos son incorrectos.

### 2.3. `chainLexLe` por composición de `piLexLe`

`chainLexLe` se define componiendo `piLexLe` dos veces (filas y luego cadenas),
en lugar de recurrir directamente sobre `k`. Esto **reutiliza las 4 propiedades
de `piLexLe`** (`refl`, `antisymm`, `total`, `trans`), evitando duplicar pruebas.

## 3. Estado actual

### Verificado

- `Core.Chain`: estructura base con `Fintype`, `CoeFun`, `ext`.
- `Core.Action`: `MulAction (P x K) (Chain A r k)`.
- `Core.Order`: `piLexLe` con sus 4 propiedades. `chainLexLe` **como función
  computable** con `refl` probado.
- `Orbits.Columns`: `Chain.column` y `Chain.cols` sobre `Fin r`.
- `Orbits.Equivalence`: `OrbitEquiv` y sus 3 propiedades.
- `Canonical.Computable`: `kappaComputable` con `foldr`.
- `Instances.JAM`: `Token Unit`, `P = Equiv.Perm (Fin 3)`, `K = Bool`,
  `LinearOrder (Token Unit)`, `allElems` (12 elementos).
- **Validación numérica PL**: `numOrbitsPL n = 2, 4, 10` para `n = 2, 3, 4`.

### Pendiente

- **`jamEquiv_iff_cols`** (1 `sorry`): puente multiset↔permutación. Requiere
  probar que `{a.column 0, a.column 1, a.column 2} = {b.column 0, b.column 1, b.column 2}`
  implica la existencia de `π : Equiv.Perm (Fin 3)` con `b.column j = a.column (π j)`.
  Trabajo: 1-2 horas.

- **`native_decide` para `n = 5..8`**: requiere `lean_exe` con `supportInterpreter := true`.
  La configuración no está resuelta todavía (Lake 4.35 tiene peculiaridades).
  Alternativa: precomputar los valores externamente y añadir como `example`
  con `decide` sobre literales.

- **Modelo BU**: instancia alternativa con `Z2.signSmul` (sign flip real).
  Requiere una segunda copia de `Instances.lean` con `K` que sign-flipea.

- **Lemas estructurales de `chainLexLe`**: `antisymm`, `total`, `trans` sobre
  `Chain A r k`. Se pueden probar por composición de los `piLexLe_*`, con un
  poco de trabajo. No bloquean `native_decide`.

- **Instancia `LinearOrder (Chain A r k)`**: depende de los 3 lemas anteriores.
  API de `LinearOrder` en Lean 4.35 cambió (`lt_iff_le_not_ge` vs `lt_iff_le_not_le`).

## 4. Comandos

```bash
# Build
lake build

# Verificar sin sorry (excepto el documentado)
grep -rn "sorry" ColumnarGSets/

# Diagnóstico de numOrbitsPL
lake env lean ColumnarGSets/Instances/JAM/Diagnose.lean
```

## 5. Deuda técnica explícita

| Item | Dificultad | Bloquea |
|---|---|---|
| `jamEquiv_iff_cols` | Media-alta | Teorema 3.10 completo |
| `native_decide` para `n=5..8` | Configuración Lake | Validación numérica completa |
| Modelo BU con sign flip | Media | Validación BU |
| `chainLexLe_antisymm/total/trans` | Media | Instancia `LinearOrder (Chain)` |

