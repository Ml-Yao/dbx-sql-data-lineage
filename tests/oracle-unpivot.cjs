const assert = require('node:assert/strict');
const SQLLogic = require('../tools/sql-logic.js');

const sql = `WITH actuals AS (
  SELECT SUM(CASE WHEN metric_name='A' THEN actual_value ELSE 0 END) AS metric_a,
         SUM(CASE WHEN metric_name='B' THEN actual_value ELSE 0 END) AS metric_b,
         period_id
  FROM metric_facts
  WHERE period_id='2026-08'
  GROUP BY period_id
), actuals_long AS (
  SELECT period_id, metric_name, metric_value
  FROM actuals
  UNPIVOT EXCLUDE NULLS (
    metric_value FOR metric_name IN (metric_a AS 'A', metric_b AS 'B')
  )
), budgets_long AS (
  SELECT period_id, metric_name, metric_value
  FROM actuals
  UNPIVOT (
    metric_value FOR metric_name IN (metric_a AS 'A', metric_b AS 'B')
  )
), joined AS (
  SELECT a.metric_name,
         NVL(a.metric_value,0) AS actual_value,
         NVL(b.metric_value,0) AS budget_value,
         NVL(a.metric_value/NULLIF(b.metric_value,0),0) AS completion
  FROM actuals_long a
  LEFT JOIN budgets_long b
    ON a.period_id=b.period_id AND a.metric_name=b.metric_name
), final_rows AS (
  SELECT joined.*,
         CASE WHEN completion>=0.9 THEN 'target' ELSE 'warning' END AS status
  FROM joined
)
SELECT * FROM final_rows`;

const parsed = SQLLogic.parse(sql, undefined, { conditionQueries: true });
assert.deepEqual(
  parsed.root.fields.map(field => field.alias),
  ['metric_name', 'actual_value', 'budget_value', 'completion', 'status'],
);
for (const scope of parsed.scopes) {
  assert.equal(new Set(scope.fields.map(field => field.id)).size, scope.fields.length);
}
for (const field of parsed.root.fields) {
  assert.deepEqual(parsed.trace(field.id).unknown, []);
}

const multiColumn = SQLLogic.parse(
  "SELECT value_a FROM facts UNPIVOT ((value_a,value_b) FOR metric_type IN ((amount_a,amount_b) AS 'A'))",
);
assert.match(multiColumn.trace(multiColumn.root.fields[0].id).unknown[0].reason, /多列映射/);

const pivot = SQLLogic.parse("SELECT category FROM facts PIVOT (SUM(amount) FOR month_id IN (1 AS jan)) p");
assert.ok(pivot.warnings.some(warning => warning.includes('PIVOT')));

console.log('Oracle UNPIVOT regression checks passed.');
