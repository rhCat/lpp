"""Execution-to-model checks for equality input domains and ordered set effects."""
from __future__ import annotations
import re
import unittest
from lpp.core.loader import load_blueprint
from lpp.core.orchestrator import run_frame
from lpp.core.validators.tla import generate_tla, TLAValidationError


def unit():
    return {
        '$schema': 'lpp/v0.2.0', 'id': 'formal_domain_case',
        'name': 'Formal domain case', 'version': '1.0', 'description': 'Bounded fixture',
        'entry_state': 'idle', 'states': {'idle': {}, 'done': {}},
        'terminal_states': {'done': {}},
        'gates': {'g': {'type': 'expression', 'expression': "cue == 'go'"}},
        'actions': {},
        'transitions': [{'id': 't_go', 'from': 'idle', 'to': 'done',
                         'on_event': 'GO', 'gates': ['g'], 'actions': []}],
    }


def execute(bp, context):
    loaded, error = load_blueprint(bp)
    if error or loaded is None:
        raise AssertionError(error)
    state, result, _, error = run_frame(loaded, context, 'GO', {}, {})
    if error:
        raise AssertionError(error)
    return state, result


class FormalDomainContract(unittest.TestCase):
    def test_declared_string_equality_can_start_with_runtime_value(self):
        bp = unit()
        bp['context_schema'] = {'properties': {'cue': {'type': 'string'}}}
        self.assertEqual('done', execute(bp, {'cue': 'go'})[0])
        spec = generate_tla(bp)
        self.assertRegex(spec, r'(?m)^\s*/\\ cue \\in CueDomain$')
        self.assertRegex(spec, r'(?m)^CueDomain == .*"go"')
        self.assertNotRegex(spec, r'(?m)^\s*/\\ cue = NULL$')

    def test_guard_then_set_extends_reachable_domain(self):
        bp = unit()
        bp['actions'] = {'change': {'type': 'set', 'target': 'cue', 'value': 'done'}}
        bp['transitions'][0]['actions'] = ['change']
        state, result = execute(bp, {'cue': 'go'})
        self.assertEqual(('done', 'done'), (state, result['cue']))
        spec = generate_tla(bp)
        self.assertIn('cue\' = "done"', spec)
        domain = re.search(r'(?m)^CueDomain == (.+)$', spec)
        self.assertIsNotNone(domain)
        self.assertIn('"go"', domain.group(1))
        self.assertIn('"done"', domain.group(1))

    def test_explicit_enum_cannot_silently_drop_guard_literal(self):
        bp = unit()
        bp['context_schema'] = {'properties': {'cue': {'type': 'string', 'enum': ['other']}}}
        self.assertEqual('done', execute(bp, {'cue': 'go'})[0])
        with self.assertRaises(TLAValidationError):
            generate_tla(bp)

    def test_declared_enum_keeps_all_admitted_input_values(self):
        bp = unit()
        bp['context_schema'] = {'properties': {'cue': {'type': 'enum', 'enum': ['go', 'stop']}}}
        self.assertEqual('done', execute(bp, {'cue': 'go'})[0])
        spec = generate_tla(bp)
        self.assertRegex(spec, r'(?m)^\s*/\\ cue \\in CueDomain$')
        self.assertIn('"stop"', spec)


if __name__ == '__main__':
    unittest.main()
