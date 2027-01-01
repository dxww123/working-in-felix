//! Supply the current import closure to every module, including disk hits.
use super::*;

impl Verification<'_> {
    pub(super) fn execute(
        &self,
        rows: &[imports::Imports],
        schedule: Schedule<'_>,
        report: &mut diagnostics::Report,
    ) -> Result<Vec<ModuleOutcome<CheckedModule, ModuleFailure>>, ExitCode> {
        let direct: Vec<_> = self
            .sources
            .iter()
            .map(|s| s.direct_imports.as_slice())
            .collect();
        let captured = report.captured();
        module_schedule::run(
            &direct,
            rows,
            schedule,
            keep_going_enabled(),
            |i| clean_path_string(&self.sources[i].path),
            |i, imports| self.check(i, imports, &captured[i]),
        )
        .map_err(|e| {
            let message = if e == module_schedule::ScheduleError::MemoryPressure {
                "insufficient available memory to start another module".to_owned()
            } else {
                format!("module scheduler failed: {e:?}")
            };
            report.error("MODULE_ERROR", "module", message);
            ExitCode::from(2)
        })
    }
}
